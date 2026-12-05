-- Prove2me | solution 1 for GlobalTheory.DefU.ClassFin.continuous_adMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:49.819439+00:00
-- url     : https://prove2.me/submissions/f22ccaf9-c99f-4d16-bbb8-dd92c4c132d4

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Theorems.hex_3e.hex_6a.Thm_Formalism_BasicNotions_finite_places_over
import Theorems.hex_99.hex_59.Thm_Formalism_MainNotions_J_finite_places_over
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_a6.hex_b2.Thm_GlobalTheory_LFun_InertChart_continuous_complMap
import Theorems.hex_bd.hex_11.Thm_GlobalTheory_QNorm_finite_places_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.ClassFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
namespace GlobalTheory.DefU.ClassFin
theorem _root_.solution : Continuous (GlobalTheory.AdeleBaseChange.adMap F E) :=
  RestrictedProduct.mapAlong_continuous (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletion E) (fun w => w.under (𝓞 F))
    (Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => GlobalTheory.QNorm.finite_places_over F E v)
    (fun w => GlobalTheory.AdeleBaseChange.locMap F w)
    (Filter.Eventually.of_forall fun w _ hx => GlobalTheory.AdeleBaseChange.locMap_int w _ hx)
    fun w => InertChart.continuous_complMap (rfl : w.under (𝓞 F) = _)
end GlobalTheory.DefU.ClassFin
