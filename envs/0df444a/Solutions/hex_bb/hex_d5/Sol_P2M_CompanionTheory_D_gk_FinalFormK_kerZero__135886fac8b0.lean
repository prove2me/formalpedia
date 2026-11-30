-- Prove2me | solution 1 for P2M_CompanionTheory_D_gk_FinalFormK_kerZero__135886fac8b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:28.770032+00:00
-- url     : https://prove2.me/submissions/a75df014-be83-420a-9df9-ff6ab5ec5f59

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_50.hex_d2.Thm_CompanionTheory_D_gk_FinalFormK_ent_lin
import Theorems.hex_f2.hex_81.Thm_CompanionTheory_D_gk_FinalFormK_ent_bdd
import Theorems.hex_70.hex_d2.Thm_CompanionTheory_D_gk_FinalFormK_dense_orb
import Theorems.hex_8a.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_act_one_coe
import Theorems.hex_89.hex_ca.Thm_CompanionTheory_D_gk_FinalFormK_ent_one
import Theorems.hex_b3.hex_05.Thm_CompanionTheory_D_Upq_Sm_IsSm_add
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_81.hex_b8.Thm_CompanionTheory_D_Upq_Sm_IsSm_sub
import Theorems.hex_ee.hex_b4.Thm_CompanionTheory_D_Upq_Sm_IsSm_zero
import Theorems.hex_9b.hex_f4.Thm_CompanionTheory_D_Upq_Sm_SmOn_add
import Theorems.hex_b0.hex_2d.Thm_CompanionTheory_D_Upq_Sm_exists_approx
import Theorems.hex_41.hex_20.Thm_CompanionTheory_D_Upq_Sm_isSm_of_mem_orbSpan
import Theorems.hex_7d.hex_d1.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_add
import Theorems.hex_f7.hex_ae.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_smul
import Theorems.hex_96.hex_ab.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_zero
import Theorems.hex_b9.hex_4a.Thm_CompanionTheory_D_gk_FinalFormK_hLie
import Theorems.hex_1d.hex_e6.Thm_CompanionTheory_D_gk_FinalFormK_nu_eq_sum
import Theorems.hex_2a.hex_13.Thm_CompanionTheory_D_gk_FinalFormK_nu_nonneg
import Theorems.hex_36.hex_e5.Thm_CompanionTheory_D_gk_Poul_IsSmForm_sub
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_df.hex_67.Thm_CompanionTheory_D_gk_admitted_PrismTransfer_IsFam_sub
import Theorems.hex_32.hex_9a.Thm_CompanionTheory_D_gk_admitted_PrismTransfer_exists_approx
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution : KerZero := by
  intro k r T X i hT hi y hy hiy
  have hy0 : (y () : T.R.H) ≠ 0 := fun h => hy (funext fun _ => Subtype.ext h)
  refine LinearMap.ext fun x => funext fun e => Subtype.ext ?_
  show (i x e : X.2.R.H) = 0
  rw [ent_one]
  have hl := ent_lin i e ()
  obtain ⟨C, Ws, hW, hb⟩ := ent_bdd hi e ()
  have h0 : ∀ a ∈ orbSpan (GG k r) T.R.σ (y ()), ent i e () a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, hg, rfl⟩ := ha
      show ent i e () (T.R.σ g (y ())) = 0
      rw [← act_one_coe T hg, ← ent_one, ← LinearMap.comp_apply, hi.equiv g hg, LinearMap.comp_apply, hiy, map_zero]
      rfl
    | zero => simpa using hl.2 0 0 IsSm.zero
    | add a b ha hb iha ihb =>
      rw [hl.1 a b (isSm_of_mem_orbSpan T.repOn (y ()).2 ha) (isSm_of_mem_orbSpan T.repOn (y ()).2 hb), iha, ihb,
        add_zero]
    | smul c a ha iha => rw [hl.2 c a (isSm_of_mem_orbSpan T.repOn (y ()).2 ha), iha, smul_zero]
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨a, ha, hxa⟩ := exists_approx (hGG k r) T.repOn T.rep.2.1 (y ()).2 (dense_orb hT hy0) (x ()).2
    (W := Ws.get) (fun j Y hY => hLie Y (hW _ (List.get_mem _ _) Y hY)) (δ := δ / (|C| * Ws.length + 1))
    (by positivity)
  have has := isSm_of_mem_orbSpan T.repOn (y ()).2 ha
  have hd : IsSm (GG k r) T.R.σ ((x () : T.R.H) - a) := IsSm.sub (x ()).2 has
  have e1 : ent i e () (x ()) = ent i e () ((x () : T.R.H) - a) := by
    conv_lhs => rw [← sub_add_cancel (x () : T.R.H) a, hl.1 _ _ hd has, h0 a ha, add_zero]
  rw [e1, zero_add]
  refine (hb _ hd).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (nu_nonneg _ _)).trans ?_)
  have h2 : nu T.R.σ Ws ((x () : T.R.H) - a) ≤ Ws.length * (δ / (|C| * Ws.length + 1)) := by
    rw [nu_eq_sum]
    refine (Finset.sum_le_sum fun j _ => (hxa j).le).trans (le_of_eq ?_)
    simp
  refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg C)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith
end CompanionTheory.D.gk.FinalFormK
