-- Prove2me | solution 1 for GlobalTheory.CompHt.le_volSlope_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:05.07567+00:00
-- url     : https://prove2.me/submissions/7a7e7d35-cc03-4186-960e-cf06371531e3

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
namespace GlobalTheory.CompHt
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) (vol : ℝ → ℝ≥0∞) (a : ℝ) :
    (a : EReal) ≤ volSlope δ vol ↔ ∀ t : ℝ, ENNReal.ofReal (δ * (a + t)) ≤ vol t := by
  rw [volSlope, le_iInf_iff]
  refine forall_congr' fun t => ?_
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot t)) (Or.inl (EReal.coe_ne_top t)), ← EReal.coe_add,
    ENNReal.ofReal_mul hδ.le, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hδ).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
  exact ⟨fun h => by
    rcases le_total (a + t) 0 with h0 | h0
    · rw [max_eq_right h0]; exact EReal.coe_ennreal_nonneg _
    · rwa [max_eq_left h0], fun h => (EReal.coe_le_coe_iff.2 (le_max_left _ _)).trans h⟩
end GlobalTheory.CompHt
