-- Prove2me | solution 1 for GlobalTheory.Amp.RadConj.det_conjL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:43:12.38526+00:00
-- url     : https://prove2.me/submissions/ed75740e-2ae5-4176-a111-0533b9aeb5aa

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRadicalEqTopSectionSplitStatement
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
import Theorems.hex_48.hex_b1.Thm_GlobalTheory_Amp_RadConj_det_eq_one_of_isNilpotent
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_Amp_RadConj_isNilpotent_of_intertwine
import Theorems.hex_f4.hex_b4.Thm_GlobalTheory_Amp_RadConj_isNilpotent_upper_sub_one
import Theorems.hex_bb.hex_c3.Thm_GlobalTheory_Amp_RadConj_skewR_skewL
import Theorems.hex_d0.hex_76.Thm_GlobalTheory_Amp_RadConj_isNilpotent_conjA
import Theorems.hex_f3.hex_22.Thm_GlobalTheory_Amp_RadConj_isNilpotent_rowL
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_Amp_RadConj_skewL_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadConj
namespace GlobalTheory.Amp.RadConj
theorem _root_.solution (k : ℕ) {r : ℕ} (x : UT r → ℂ) : LinearMap.det (conjL k (upper x)) = 1 := by
  have h := isNilpotent_upper_sub_one x
  rw [conjL, LinearMap.det_prodMap, det_eq_one_of_isNilpotent (isNilpotent_rowL _ h),
    det_eq_one_of_isNilpotent (isNilpotent_of_intertwine (skewL r) (Function.LeftInverse.injective skewR_skewL) _ _
      (skewL_conj _) (isNilpotent_conjA _ h)), one_mul]
end GlobalTheory.Amp.RadConj
