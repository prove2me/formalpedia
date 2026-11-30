-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.hasDerivAt_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:32.861567+00:00
-- url     : https://prove2.me/submissions/fb750066-fb6a-472b-920e-c99b1529c507

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_bb.hex_84.Thm_CompanionTheory_D_gk_FinalFormK_hasDerivAt_rho
import Theorems.hex_73.hex_3a.Thm_CompanionTheory_D_gk_FinalFormK_LR_coe
import Theorems.hex_3f.hex_e2.Thm_CompanionTheory_D_Upq_Sm_IsSm_hasDerivAt
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_62.hex_73.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_congr
import Theorems.hex_3f.hex_0d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_hasDerivAt
import Theorems.hex_f7.hex_ae.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_smul
import Theorems.hex_62.hex_7c.Thm_CompanionTheory_D_gk_FinalFormK_URep_dense
import Theorems.hex_a7.hex_b7.Thm_CompanionTheory_D_gk_FinalFormK_act_coe
import Theorems.hex_b9.hex_4a.Thm_CompanionTheory_D_gk_FinalFormK_hLie
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_23.hex_35.Thm_CompanionTheory_Zuck_URep_dsig_coe
import Theorems.hex_0e.hex_9b.Thm_CompanionTheory_Zuck_URep_sig_coe
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
theorem _root_.solution {X : Obj k r} (hX : X.1.OK) {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {T : X.2.R.H → H'} (hl : Lin (GG k r) X.2.R.σ T) (hb : Bdd (GG k r) (InLieHpk k r) X.2.R.σ T)
    {Z : Mx k r} (hZ : InLieHpk k r Z) (x : M X) (c : X.1.ι) :
    HasDerivAt (fun t => T (act X (ex Z t) x c)) (T (LR X Z x c)) 0 := by
  let Tl : X.2.R.smSub →ₗ[ℂ] H' :=
    { toFun := fun v => T v
      map_add' := fun v w => hl.1 _ _ v.2 w.2
      map_smul' := fun a v => hl.2 a _ v.2 }
  have e : (fun t => T (act X (ex Z t) x c)) = fun t => ∑ d, X.1.ρ (ex Z t) c d • T (X.2.R.σ (ex Z t) (x d)) := by
    funext t
    have : act X (ex Z t) x c = ∑ d, X.1.ρ (ex Z t) c d • X.2.sig (ex Z t) (x d) := by
      refine Subtype.ext ?_
      simp only [act_coe X (hLie Z hZ t), Submodule.coe_sum, Submodule.coe_smul, URep.sig_coe _ (hLie Z hZ t)]
    show Tl _ = _
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, ← URep.sig_coe _ (hLie Z hZ t)]
    rfl
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun d _ => (hasDerivAt_rho hX hZ c d).smul
    (hb.hasDerivAt hl X.2.repOn X.2.rep.2.1 (URep.dense X.2) hLie (x d).2 (hLie Z hZ))
  rw [e]
  refine h1.congr_deriv (Eq.symm ?_)
  have : LR X Z x c = X.2.dsig Z (x c) + ∑ d, X.1.dR Z c d • x d := by
    refine Subtype.ext ?_
    rw [LR_coe X hZ, Submodule.coe_add, URep.dsig_coe _ hZ, Submodule.coe_sum]
    rfl
  show Tl _ = _
  rw [this, map_add, map_sum]
  simp only [ex_zero, hX.one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, X.2.repOn.map_one, map_smul]
  congr 1
  show T _ = T _
  rw [URep.dsig_coe _ hZ]
  rfl
end CompanionTheory.D.gk.FinalFormK
