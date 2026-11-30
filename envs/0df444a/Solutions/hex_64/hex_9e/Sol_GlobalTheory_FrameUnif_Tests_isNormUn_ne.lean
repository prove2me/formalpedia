-- Prove2me | solution 1 for GlobalTheory.FrameUnif.Tests.isNormUn_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:50.447217+00:00
-- url     : https://prove2.me/submissions/40b56df6-c750-42ba-b203-cb0438b63eeb

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
import Theorems.hex_14.hex_bf.Thm_GlobalTheory_FrameUnif_Tests_normConst_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.FrameUnif.Tests
theorem _root_.solution {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
    {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
    {M : ModelsOf F r} {k : Fin F.n} (T : ThetaData e F M k) (un : (M.X k).dom → FrPt Xo c (CAt σ))
    (h : IsNormUn T un) (x : (M.X k).dom) : ∃ κ : ℂ, κ ≠ 0 ∧ IsThetaPt T (T.co.symm x.1) κ (un x) := by
  obtain ⟨κ, h1, h2⟩ := h x
  refine ⟨κ, fun h0 => ?_, h2⟩
  have hd := (T.norm (T.co.symm x.1) (by simpa using x.2)).1.ne_zero
  have hc := normConst_pos (fun j => relab c σ (e j).1) (M.X k).ξ0_ne
  rw [h0] at h1
  have : (normConst (fun j => relab c σ (e j).1) (M.X k).ξ0 : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact mul_ne_zero this hd (by simpa using h1.symm)
end GlobalTheory.FrameUnif.Tests
