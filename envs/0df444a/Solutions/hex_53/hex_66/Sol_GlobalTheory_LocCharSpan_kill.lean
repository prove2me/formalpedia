-- Prove2me | solution 1 for GlobalTheory.LocCharSpan.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T15:27:47.63584+00:00
-- url     : https://prove2.me/submissions/3b376f6e-deb9-47e2-afd2-e13f3501b4ad

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NsmulMemSpanOfCardLe
import Definitions.hex_4b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCharacterH1FiniteLevelsStatement
import Definitions.hex_04.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulScalarClassEqSmulAddCoboundaryModPrimeP
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_37.hex_6c.Thm_UpperTheory_V_X_Lev_mk_eq_zero
import Theorems.hex_fd.hex_20.Thm_UpperTheory_V_X_Lev_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.LocCharSpan
open UpperTheory.V.X
variable {O Γ : Type} [CommRing O] [TopologicalSpace O] [Group Γ] [TopologicalSpace Γ]
omit [TopologicalSpace O]
namespace GlobalTheory.LocCharSpan
theorem _root_.solution (p : O) (θ : Γ →* Oˣ) (h : H1 (Formalism.GaloisCohomology.scalRep (Lev p) θ)) : p • h = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have h0 : p • z = 0 := Subtype.ext (funext fun s => by
    obtain ⟨y, hy⟩ := Lev.mk_surjective p (z.1 s)
    change p • z.1 s = 0
    rw [← hy, ← map_smul, Lev.mk_eq_zero]
    exact Dvd.intro _ rfl)
  rw [← Submodule.Quotient.mk_smul, h0, Submodule.Quotient.mk_zero]
end GlobalTheory.LocCharSpan
