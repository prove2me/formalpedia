-- Prove2me | solution 1 for GlobalTheory.RootEx.VolN.isHaarMeasure_volN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:59.995867+00:00
-- url     : https://prove2.me/submissions/59035e29-5494-4dd6-8d24-3997ae1566bf

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Theorems.hex_db.hex_de.Thm_GlobalTheory_RootEx_VolN_mul_mkNel
import Theorems.hex_f7.hex_fe.Thm_GlobalTheory_RootEx_VolN_det_lm_N
import Theorems.hex_08.hex_8c.Thm_GlobalTheory_RootEx_VolN_continuous_co
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_RootEx_VolN_continuous_mkNel
import Theorems.hex_f7.hex_59.Thm_GlobalTheory_RootEx_VolN_volN_eq
import Theorems.hex_92.hex_40.Thm_GlobalTheory_RootEx_VolN_map_volN_of_affine
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.VolN
open GlobalTheory.RootEx.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
namespace GlobalTheory.RootEx.VolN
theorem _root_.solution (p : ℕ) : (volN ν n c p).IsHaarMeasure := by
  obtain ⟨_, _⟩ := SplitWeil.Model.secondCountable_and_t2_local_field (k := k)
  refine { lt_top_of_isCompact := fun K hK => ?_, map_mul_left_eq_self := fun g => ?_, open_pos := fun U hU hne => ?_ }
  · rw [volN_eq, MeasurableEquiv.map_apply, ← MeasurableEquiv.image_symm]
    exact (hK.image (continuous_co p)).measure_lt_top
  · exact map_volN_of_affine ν p _ _ (det_lm_N p g) _ (mul_mkNel p g)
  · rw [volN_eq, MeasurableEquiv.map_apply]
    obtain ⟨g, hg⟩ := hne
    exact (hU.preimage (continuous_mkNel p)).measure_ne_zero _ ⟨co p g, by simpa [mkNel_co] using hg⟩
end GlobalTheory.RootEx.VolN
