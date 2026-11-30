-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.realComp_atReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:45:28.068162+00:00
-- url     : https://prove2.me/submissions/1ef77795-ed99-4b60-9754-ca4cf540b350

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Theorems.hex_bf.hex_6f.Thm_GlobalTheory_AutFunCompare_mapH_extH_self
import Theorems.hex_88.hex_67.Thm_GlobalTheory_AutFunCompare_projInf_ofInf
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul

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
theorem _root_.solution (τ : E →+* ℂ) (u : GReal V τ) : realComp hc V τ (atReal hc V τ u) = u := by
  classical
  show realCompInf hc V τ (IndefiniteRowSideFullHecke.AdelicUnitaryGroups.projInf hc V (ofInf hc V (atRealInf hc V τ u))) = u
  rw [projInf_ofInf]
  refine Subtype.ext (Units.ext (Matrix.ext fun r s => ?_))
  show locMap hc τ ((HA.mat _ _ _ (mapH hc.sig V.gram (evW (placeOf F τ))
    (extH hc.sig V.gram (sgW (placeOf F τ)) (sgW_mul _) _))).1 r s) = _
  rw [mapH_extH_self _ _ _ _ _ (fun a => Pi.single_eq_same _ a)]
  exact (locEquiv hc τ).apply_symm_apply _
end GlobalTheory.AutFunCompare
