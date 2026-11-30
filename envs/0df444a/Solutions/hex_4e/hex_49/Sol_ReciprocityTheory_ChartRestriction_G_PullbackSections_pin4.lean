-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.pin4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:59.561875+00:00
-- url     : https://prove2.me/submissions/05c93ef5-7c6f-4a91-9285-970d65800dec

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_af.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
import Definitions.hex_9f.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin4
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
include hU
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hPP : PPSemicharSt) (Wu : UnitAt W) (hu : ∀ τ' i', ‖dmin (U.X k).Gm x.1 τ' i'‖ = 1)
    (hw : A.w0 = H.w0) (a : (W.F.Di (W.ik k)).La) :
    ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a) := by
  rw [hPP Xo c σ r U hU k x W Wu hu a]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (W.F.Di (W.ik k)).EF a (H.w0 • a) := ⟨_, rfl⟩
  rw [← hn]
  have hv := (W.φ k a).2
  have hsm : ((H.w0 : E) • ((W.φ k a : (U.X k).Λ) : Fin r → E)) =
      ((W.φ k (H.w0 • a) : (U.X k).Λ) : Fin r → E) := by
    rw [LinearEquiv.map_smul, Submodule.coe_smul]
    rfl
  have he := A.eps_eq _ hv
  rw [hw, hsm, A.im_eq _ hv _ (W.φ k (H.w0 • a)).2] at he
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = Algebra.trace ℚ E ((U.X k).ξ0 * herm (U.X k).Gm
      ((W.φ k a : (U.X k).Λ) : Fin r → E) ((W.φ k (H.w0 • a) : (U.X k).Λ) : Fin r → E)) := ⟨_, rfl⟩
  rw [← hq] at he
  have hi := W.isom k a (H.w0 • a)
  rw [neg_mul, map_neg, ← hq, ← hn] at hi
  have hqr : (q : ℝ) = -(n : ℝ) := by
    have := congrArg (fun t : ℚ => (t : ℝ)) hi
    push_cast at this
    linarith
  have hc : Real.cos (Real.pi * (A.sg * (q : ℝ))) = (-1 : ℝ) ^ n := by
    rw [hqr]
    rcases A.sg_pm with h | h <;> rw [h]
    · rw [show Real.pi * (1 * -(n : ℝ)) = -((n : ℝ) * Real.pi) by ring, Real.cos_neg, Real.cos_int_mul_pi]
    · rw [show Real.pi * (-1 * -(n : ℝ)) = (n : ℝ) * Real.pi by ring, Real.cos_int_mul_pi]
  rw [hc] at he
  have hC := congrArg (fun t : ℝ => (t : ℂ)) he
  push_cast at hC
  exact hC
end ReciprocityTheory.ChartRestriction.G.PullbackSections
