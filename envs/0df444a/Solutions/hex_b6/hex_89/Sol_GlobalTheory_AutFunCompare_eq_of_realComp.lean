-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.eq_of_realComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:44.649774+00:00
-- url     : https://prove2.me/submissions/c638ef10-ba4e-4e77-b583-204c7bda58da

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_4c.hex_be.Thm_GlobalTheory_AutFunCompare_eq_of_proj
import Theorems.hex_be.hex_97.Thm_GlobalTheory_AutFunCompare_infTens_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution {ι : Type} (t : ι → (E →+* ℂ)) (ht : ∀ w, ∃ i, placeOf F (t i) = w)
    {g h : GA hc V} (h1 : IndefiniteRowSideFullHecke.AdelicUnitaryGroups.projFin hc V g = IndefiniteRowSideFullHecke.AdelicUnitaryGroups.projFin hc V h)
    (h2 : ∀ i, realComp hc V (t i) g = realComp hc V (t i) h) : g = h := by
  refine eq_of_proj hc V (HA_ext _ _ fun r s => infTens_ext fun w => ?_) h1
  obtain ⟨i, rfl⟩ := ht w
  exact (locMap_bijective hc (t i)).1 (congrArg (fun x : GReal V (t i) => x.1.1 r s) (h2 i))
end GlobalTheory.AutFunCompare
