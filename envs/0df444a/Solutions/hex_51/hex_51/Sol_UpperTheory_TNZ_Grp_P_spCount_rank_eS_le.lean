-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spCount.rank_eS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:18:44.821865+00:00
-- url     : https://prove2.me/submissions/f4a03fdd-1e68-4294-be86-e42f17cba530

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_4e.hex_54.Thm_UpperTheory_TNZ_Grp_P_spCount_eq_zero_of_eval
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_0e.Thm_GlobalTheory_CMVal_IdealIdele_ind
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_4f.hex_2e.Thm_GlobalTheory_Fc_Built_ind
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_62.hex_94.Thm_GlobalTheory_Svd_StdTie_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
import Theorems.hex_f3.hex_b9.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
import Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.TNZ.Grp.P_spCount
theorem _root_.solution {A B : Type} [Fintype A] [Fintype B] [LinearOrder B] {m : A → Type}
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] {c : A → B → Type} [∀ a j, Fintype (c a j)]
    [∀ a j, DecidableEq (c a j)] (g : ∀ a, (Σ j, c a j) ≃ m a) {X : Type} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ (relParab k g) X) (η : Levi k m → ℂ) :
    Module.rank ℂ ↥(eS (leviK k m) η (smInd (relParab k g) τ)) ≤ Module.rank ℂ X := by
  let ev : ↥(eS (leviK k m) η (smInd (relParab k g) τ)) →ₗ[ℂ] X :=
    { toFun := fun F => (F : smoothPart (ind (relParab k g) τ)).1.1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.rank_le_of_injective ev fun F F' h => ?_
  have hd : ((F - F' : ↥(eS (leviK k m) η (smInd (relParab k g) τ))) : smoothPart (ind (relParab k g) τ)) = 0 := by
    apply eq_zero_of_eval g τ η _ (F - F').2
    change F.1.1.1 1 - F'.1.1.1 1 = 0
    rw [sub_eq_zero]
    exact h
  exact sub_eq_zero.1 (Subtype.ext hd)
end UpperTheory.TNZ.Grp.P_spCount
