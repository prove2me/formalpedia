-- Prove2me | solution 1 for GlobalTheory.LeadBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:18:06.117794+00:00
-- url     : https://prove2.me/submissions/a030e23d-1c28-4034-8445-4969074551f8

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_84.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulProd
import Theorems.hex_99.hex_a0.Thm_GlobalTheory_LeadBound_IsDom_of_bdd
import Theorems.hex_22.hex_88.Thm_GlobalTheory_LeadBound_IsDom_smul
import Theorems.hex_a0.hex_ad.Thm_GlobalTheory_LeadBound_IsDom_sum
import Theorems.hex_06.hex_5e.Thm_GlobalTheory_LeadBound_IsDom_mul_pow
import Theorems.hex_5b.hex_c3.Thm_GlobalTheory_LeadBound_IsDom_mul_prod
import Theorems.hex_a6.hex_bc.Thm_GlobalTheory_LeadBound_IsDom_of_sq_le
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LeadBound
open ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LeadBound
theorem _root_.solution : ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r) (T a δ : ℕ), a ≤ T + 1 →
    ∀ (t : Fin δ → Frame X.Ψ r → ℂ), (∀ k, X.IsBddSec G (t k)) → ∀ cc : (Fin (nd X) → ℕ) → Fin δ → ℂ,
    X.IsBddSec (G + T • Xa.L) (leadM X Fl.s Fl.w0 t T a cc) ∧
    ∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm (G + T • Xa.L) (leadM X Fl.s Fl.w0 t T a cc) x ^ 2 ≤
      C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ T := by
  intro r X Xa Fl G T a δ ha t ht cc
  set W : Frame X.Ψ r → ℝ := fun x => ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 with hWdef
  have hW : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨K0, hK0⟩ := Fl.denom_le_family
  obtain ⟨K1, hK1⟩ := Fl.s_le_w
  have hw0 : IsDom X (fun x => Real.sqrt (W x)) Xa.L 1 Fl.w0 :=
    IsDom.of_sq_le Fl.weightForm_vanishes.1.1 hW hK0
  have hs : ∀ k, IsDom X (fun x => Real.sqrt (W x)) Xa.L 1 (Fl.s k) := fun k =>
    IsDom.of_sq_le (Fl.s_van k).1.1 hW (K := K1) fun x hx =>
      (Finset.single_le_sum (f := fun k => X.pnorm Xa.L (Fl.s k) x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans (hK1 x hx)
  have e : leadM X Fl.s Fl.w0 t T a cc = ∑ α ∈ multiLt (nd X) a, ∑ k,
      cc α k • (t k * (∏ q, Fl.s q ^ α q) * Fl.w0 ^ (T - ∑ q, α q)) := by
    funext x
    simp only [leadM, monoM, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Finset.prod_apply,
      Pi.pow_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hD : IsDom X (fun x => Real.sqrt (W x)) (G + T • Xa.L) T (leadM X Fl.s Fl.w0 t T a cc) := by
    rw [e]
    refine IsDom.sum _ fun α hα => IsDom.sum _ fun k _ => IsDom.smul _ ?_
    have hlt : ∑ q, α q < a := by
      simpa [multiLt, Finset.Nat.mem_antidiagonalTuple] using hα
    have hle : ∑ q, α q ≤ T := by omega
    have h := ((IsDom.of_bdd (ht k)).mul_prod Finset.univ hs α).mul_pow hw0 (T - ∑ q, α q)
    rwa [add_assoc, ← add_nsmul, zero_add, Nat.add_sub_cancel' hle] at h
  obtain ⟨hb, C, hC⟩ := hD
  refine ⟨hb, C ^ 2, fun x hx => ?_⟩
  calc _ ≤ (C * Real.sqrt (W x) ^ T) ^ 2 :=
        pow_le_pow_left₀ (pnorm_nonneg X _ _ _) (hC x hx) 2
    _ = C ^ 2 * (Real.sqrt (W x) ^ 2) ^ T := by ring
    _ = C ^ 2 * W x ^ T := by rw [Real.sq_sqrt (hW x)]
end GlobalTheory.LeadBound
