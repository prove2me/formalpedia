-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Exh.Model.hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:08.014984+00:00
-- url     : https://prove2.me/submissions/79c16c42-ea5a-4bda-8ca1-3554261ac92a

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegment
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_76.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureCondition
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsPlacesSingleton
import Theorems.hex_e8.hex_7f.Thm_GlobalTheory_Core_Rk_Exh_Model_exists_defin
import Theorems.hex_2d.hex_fb.Thm_GlobalTheory_Core_Rk_Exh_Model_exists_places_singleton
import Theorems.hex_06.hex_17.Thm_GlobalTheory_Core_Rk_Exh_Model_form_one
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_Core_Rk_Exh_Model_exists_occ
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_Core_Rk_Exh_Model_isCartanInv_neg
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_NegSpace_sigOK_neg
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_2f.hex_38.Thm_GlobalTheory_ThetaMean_Model_isAniso_posSpace
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Exh GlobalTheory.Core.Rk.Exh.Model
open scoped ComplexConjugate Matrix NNReal ComplexOrder Kronecker
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Core.Rk.Exh.Model
theorem _root_.solution (D : D7) (n r : ℕ) : ∃ (ψ : _) (θ : _) (A W : HSp D) (χA χW : _) (om : WRep A W) (cA : _) (a : _) (β : _) (w : _)
    (m : Measure (GA D A)) (sW : RealMat W) (Φ : _), A.rank = n ∧ W.rank = r ∧ Defin θ A cA a ∧ W.SigOK ∧
    (∃ η, GlobalTheory.WeilParts.IsEtaTilde D η) ∧ IsWeilDatumO ψ A W χA χW om ∧ Places A β {w} ∧ m.IsHaarMeasure ∧
    Occ ψ θ sW om m β {w} (fun _ => 1) Φ ∧
    (r = 0 → 5 ≤ n → Form θ A cA β {w} χW W.rank n (fun _ => 1) (LFun.segFam 1 n)) := by
  let A : HSp D := Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral n
  let W : HSp D := Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral r
  obtain ⟨⟨θ, hθ⟩, -⟩ := GlobalTheory.Ker.exists_infFam_and_stdChar D
  have hA : A.SigOK := Examples₂.posSpace_sigOK _ _
  have hW : W.SigOK := Examples₂.posSpace_sigOK _ _
  have hW' := GlobalTheory.NegSpace.sigOK_neg _ W hW
  obtain ⟨cA, a, hd⟩ := exists_defin hθ hA fun _ => rfl
  obtain ⟨β, w, hP⟩ := exists_places_singleton A
  obtain ⟨ψ, η, om, Φ, hη, hom, -, hO⟩ := exists_occ (W := GlobalTheory.NegSpace.neg W) hθ hA (fun _ => rfl) hW'
    (isCartanInv_neg hW fun _ => rfl)
  refine ⟨ψ, θ, A, _, _, _, om, cA, a, β, w, Measure.haar, _, Φ, rfl, rfl, hd, hW', ⟨η, hη⟩, hom, hP, inferInstance,
    hO β hP.frame _ _ inferInstance, ?_⟩
  rintro rfl h5
  exact form_one θ (GlobalTheory.ThetaMean.Model.isAniso_posSpace n) h5 cA β _
end GlobalTheory.Core.Rk.Exh.Model
