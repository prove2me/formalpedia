-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Rt.tame_param_le_of_tame_coupled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:34.282736+00:00
-- url     : https://prove2.me/submissions/128674f9-12b4-4aa6-86d0-d8b166e8ca48

import Mathlib
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameParameterCoupled
import Definitions.hex_f1.hex_2b.Def_Development_DiscreteGroups_GlobalIrreducibility_IneEqOfHasGreenLe
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_23.hex_95.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SglobDzBigDef
import Definitions.hex_c9.hex_45.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsRc
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_7c.hex_00.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TameParamRecordLe
import Theorems.hex_5c.hex_b7.Thm_DiscreteGroups_sglob_DzType_big_of_le_nV
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CuspRep_ParLawsT_isRecT_locRecT
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_31.hex_50.Thm_GlobalTheory_LocGL_IrrGL_isCusp_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_11.Thm_GlobalTheory_SuperCusp_isCuspidal_of_isSupercuspidal
import Theorems.hex_02.hex_18.Thm_GlobalTheory_TameRecord_glMap_symm_apply
import Theorems.hex_3d.hex_5a.Thm_GlobalTheory_TameRecord_isSupercuspidal_comp
import Theorems.hex_df.hex_3a.Thm_GlobalTheory_TameRecord_iso_pull
import Theorems.hex_be.hex_38.Thm_GlobalTheory_TameRecord_transRep_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open GlobalTheory.TameRecord
namespace DiscreteGroups.sglob.DzType.Rt
theorem _root_.solution : _root_.DiscreteGroups.sglob.DzType.DepthZeroInertiaBigAlt → ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (I : Ident D) (rc : GlobalTheory.SerSys.Corr D), _root_.GlobalTheory.TypeRec.IsSeriesCorrespondence hL T I rc → ∀ (L : ∀ k, LabelDatum (D.host.g k)) (k : Fin 2) (v : D.nd.PlG k) (κ : IsLocalRing.ResidueField (D.nd.plOm.1 (D.naut.plGw k v)) ≃+* Formalism.CyclotomicNorms.Fbar (D.host.g k)), TameCoupled (D.nd.plOm.1 (D.naut.plGw k v)) κ (D.ntypes.tg k v) (L k).gen → DiscreteGroups.sglob.DzType.Rt.TameParamLe D.R.nV (L k) (fun a => D.naut.inePol a (D.ntypes.tg k v)) (fun π : Supp.GLRep _ => rc k v π.1 π.2) := by
  intro hDZ hL D T I rc hrc L k v κ hκ ρ hb hρ τ P hP hinf
  haveI : IsTotallyComplex D.host.E := D.sp.cm.cmUnram.1
  obtain ⟨n, π⟩ := ρ
  have hs : GlobalTheory.PRep.IsSmooth π.ρ := hρ.2.2.1
  set σ := transRep I k v π hρ.2.1 hs
  have hsc : GlobalTheory.PRep.IsSupercuspidal σ.ρ :=
    isSupercuspidal_comp π.ρ _ (Matrix.GeneralLinearGroup.map (I.i k v).toRingHom)
      (continuous_glMap _ (continuous_symm _ (I.i k v) (I.cont k v))) (continuous_glMap _ (I.cont k v))
      (glMap_apply_symm (I.i k v)) (glMap_symm_apply (I.i k v)) hρ.2.2
  have hcusp : (GlobalTheory.LocLanglands.cls σ).IsCusp := GlobalTheory.LocGL.IrrGL.isCusp_of.2 ⟨hρ.1, GlobalTheory.SuperCusp.isCuspidal_of_isSupercuspidal _ n _ σ.ρ hsc⟩
  have hinf' : GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map (I.i k v).toRingHom)) τ := by
    rw [transRep_comp]; exact hinf
  show D.naut.inePol (rc k v n π) (D.ntypes.tg k v) = _
  rw [T.inePol _ _ _ (D.ntypes.tg_mem k v), hrc k v n σ π (iso_pull I k v π hρ.2.1 hs)]
  exact hDZ D.host.E D.nd.Om (D.host.g k) _ _ (D.nd.plOm.2 (D.naut.plGw k v)) _
    (_root_.GlobalTheory.CuspRep.ParLawsT.isRecT_locRecT hL _) (I.i k v) (I.cont k v) κ (L k) _ (D.ntypes.tg_mem k v) hκ n (Or.inr (DiscreteGroups.sglob.DzType.big_of_le_nV D k hb)) σ hcusp
    τ P hP hinf'
end DiscreteGroups.sglob.DzType.Rt
