-- Prove2me | solution 1 for GlobalTheory.PeterssonRigid.gram_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:38.521217+00:00
-- url     : https://prove2.me/submissions/18a57f96-4640-4762-9c8c-5ee4a824ddd0

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
import Theorems.hex_9f.hex_16.Thm_GlobalTheory_PeterssonRigid_gram_isHermitian
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_PeterssonCompare_abs_psgn
import Theorems.hex_03.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_gram_isHermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PeterssonRigid
theorem _root_.solution {n : ℕ} (X : Data E (n + 1)) {x : Frame X.Ψ (n + 1)} (hx : x ∈ X.dom) (τ : X.Ψ)
    (h1 : ∀ i, ‖dmin X.Gm x τ i‖ = 1) : gram τ.1 X.Gm (mat x τ) 0 0 = (psgn X.p0 1 : ℂ) := by
  let i : Fin (n + 1 + 1) := ⟨1, by omega⟩
  have e : dmin X.Gm x τ i = gram τ.1 X.Gm (mat x τ) 0 0 := by
    unfold dmin lminor
    exact Matrix.det_fin_one _
  have hp := (hx τ).2 i
  have hn := h1 i
  rw [e] at hp hn
  have hr : (((gram τ.1 X.Gm (mat x τ) 0 0).re : ℝ) : ℂ) = gram τ.1 X.Gm (mat x τ) 0 0 :=
    (gram_isHermitian X τ.1 _).coe_re_apply_self 0
  rw [← hr, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [← hr]
  congr 1
  have ha := GlobalTheory.PeterssonCompare.abs_psgn X.p0 1
  change 0 < psgn X.p0 1 * _ at hp
  rcases (abs_eq zero_le_one).1 ha with h | h <;> rcases (abs_eq zero_le_one).1 hn with h' | h' <;>
    rw [h, h'] at hp <;> first | exact h'.trans h.symm | norm_num at hp
end GlobalTheory.PeterssonRigid
