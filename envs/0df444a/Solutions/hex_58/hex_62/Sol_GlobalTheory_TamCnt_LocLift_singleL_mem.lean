-- Prove2me | solution 1 for GlobalTheory.TamCnt.LocLift.singleL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:11:36.216544+00:00
-- url     : https://prove2.me/submissions/423edcbc-2081-4747-8dac-a5ff5828510d

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_98.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjective
import Theorems.hex_99.hex_38.Thm_MassDataLevelSSteps_EvalVSpec_evalV_singleL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.LocLift
open MassDataLevelSSteps.EvalVW MassDataLevelSSteps.EvalVSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
open Classical
namespace GlobalTheory.TamCnt.LocLift
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) (hx : x ∈ v.adicCompletionIntegers F) :
    singleL v x ∈ intAf F := by
  intro w
  by_cases h : w = v
  · subst h
    rw [evalV_singleL]; exact hx
  · have : evalV F w (singleL v x) = 0 :=
      RestrictedProduct.single_eq_of_ne (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) x h
    rw [this]; exact zero_mem _
end GlobalTheory.TamCnt.LocLift
