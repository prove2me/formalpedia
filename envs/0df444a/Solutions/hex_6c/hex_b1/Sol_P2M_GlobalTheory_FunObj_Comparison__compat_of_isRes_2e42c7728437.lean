-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__compat_of_isRes_2e42c7728437
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:20:06.057741+00:00
-- url     : https://prove2.me/submissions/2fa177bc-4fe8-4b18-ae0b-16f6b86ff1b5

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_6e.hex_5b.Thm_P2M_GlobalTheory_FunObj_Comparison__vEq_f8872232cb40
import Theorems.hex_4c.hex_ca.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_tmul_ee6adbd34a77
import Theorems.hex_0e.hex_9f.Thm_P2M_GlobalTheory_FunObj_Comparison__cptO_apply_4512bded5bc3
import Theorems.hex_54.hex_2e.Thm_P2M_GlobalTheory_FunObj_Comparison__cptO_mem_77f48680297a
import Theorems.hex_5f.hex_79.Thm_P2M_GlobalTheory_FunObj_Comparison__exists_resS_eq_ae85b2a3bbdf
import Theorems.hex_c3.hex_da.Thm_P2M_GlobalTheory_FunObj_Comparison__mk_eq_zero_iff_9001e20ae17a
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f2.hex_bb.Thm_Formalism_TwoAdicCyclotomicDecomposition_TwoAdicValuation_vEq
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {w : Pl D.host.E} {χ : HChar D.host.E} {c : (kP w)ˣ →* ℂˣ} (ht : χ.TameAt w) (hc : IsRes χ w c) :
    Compat (resS D.host.F w) (cptO w) c (χ.loc w) := by
  intro s u k hu hk
  obtain ⟨a, h1, h2⟩ := exists_resS_eq w s
  have := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  have h3 : Valued.v (cptO w (oToS D.host.F D.host.E a)) = 1 :=
    le_antisymm (cptO_mem w _)
      (not_lt.1 fun h => u.ne_zero ((hu.trans h1).trans ((mk_eq_zero_iff w a).2 h)))
  have h0 : cptO w (oToS D.host.F D.host.E a) = algebraMap D.host.E (Kw w) a :=
    (cptO_apply w _).trans (cpt_tmul w _)
  rw [h0] at h2 h3
  rw [← hk] at h2
  have h4 : (a : D.host.E) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h3
    exact zero_ne_one h3
  rw [hc a (Units.mk0 _ h4) u rfl (hu.trans h1), HChar.locK, MonoidHom.comp_apply, eq_comm, ← mul_inv_eq_one, ← map_inv,
    ← map_mul]
  refine isTame_loc ht _ ((vEq w).lt_one_iff_lt_one.2 ?_)
  have h5 : ((atFin w (Units.mk0 _ h4) : (Kw w)ˣ) : Kw w) = algebraMap D.host.E (Kw w) a := rfl
  rwa [Units.val_mul, Units.val_inv_eq_inv_val, ← mul_inv_cancel₀ (atFin w (Units.mk0 _ h4)).ne_zero, ← sub_mul, h5,
    map_mul, map_inv₀, h3, inv_one, mul_one]
end GlobalTheory.FunObj.Comparison₂
