-- Prove2me | solution 1 for GlobalTheory.Amp.RadConj.cont_pTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:50:16.049928+00:00
-- url     : https://prove2.me/submissions/bf87bf67-fc19-4aa3-8d32-a43635373738

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRadicalEqTopSectionSplitStatement
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
import Theorems.hex_4b.hex_b4.Thm_GlobalTheory_Amp_Model_cont_pOf
import Theorems.hex_70.hex_ee.Thm_GlobalTheory_Amp_PSplit_cont_pOf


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
theorem _root_.solution (k r j : ℕ) : Continuous (pTop k r j) := by
  refine (Model.cont_pOf k r).comp (Continuous.prodMk (continuous_pi fun p => ?_)
    (Continuous.prodMk (continuous_pi fun p => ?_) (continuous_pi fun p => ?_))) <;>
  split_ifs <;> fun_prop
end GlobalTheory.Amp.RadConj
