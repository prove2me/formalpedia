-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.injectivity_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:52.373103+00:00
-- url     : https://prove2.me/submissions/47a91881-11aa-4b49-a8a4-d2eec6992e60

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_a7.hex_b7.Thm_CompanionTheory_D_gk_FinalFormK_act_coe
import Theorems.hex_26.hex_26.Thm_CompanionTheory_D_gk_FinalFormK_inv_of_ds
import Theorems.hex_f5.hex_cc.Thm_CompanionTheory_D_gk_FinalFormK_schur_GM
import Theorems.hex_2b.hex_c0.Thm_CompanionTheory_D_gk_FinalFormK_inner_inv
import Theorems.hex_e0.hex_0c.Thm_CompanionTheory_D_gk_FinalFormK_cf_eq
import Theorems.hex_d1.hex_e8.Thm_CompanionTheory_D_gk_FinalFormK_exists_pr
import Theorems.hex_31.hex_8c.Thm_CompanionTheory_D_gk_FinalFormK_integrable_mul_coef
import Theorems.hex_31.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_kfin_sm
import Theorems.hex_e8.hex_52.Thm_CompanionTheory_D_gk_FinalFormK_exists_kfin
import Theorems.hex_cc.hex_91.Thm_CompanionTheory_D_gk_Poul_IsSmForm_continuous
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_ea.Thm_CompanionTheory_LimBd_SchurHpk_isIrredOn_of_ds
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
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
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution : InjStep := by
  classical
  intro k r X S T m hX hσ hT hD hm hC x hx
  have := inv_of_ds hσ
  obtain ⟨w, hw0, hwK⟩ := exists_kfin hσ
  have hws := kfin_sm hσ hwK
  obtain ⟨e, he, hS⟩ := schur_GM hσ
  have key : ∀ x : M X, (∀ s p, IsHom X (one (T s)) p → p x = 0) → ∀ c, ⟪w, (x c : X.2.R.H)⟫_ℂ = 0 := by
    intro x hx c
    have h0 : ∀ b, Integrable (fun g : GM k r => cf X b w x g * (⟪w, X.2.R.σ g.mat w⟫_ℂ * X.1.ρ g.mat c b)) haar ∧
        ∫ g : GM k r, cf X b w x g * (⟪w, X.2.R.σ g.mat w⟫_ℂ * X.1.ρ g.mat c b) ∂haar = 0 := fun b => by
      obtain ⟨I, _, s, y, y', hy⟩ := hC w w hwK hwK c b
      have hI := (exists_pr hX hD hm X.2 b hws w).1 x
      have e : (fun g : GM k r => cf X b w x g * (⟪w, X.2.R.σ g.mat w⟫_ℂ * X.1.ρ g.mat c b)) =
          fun g => ∑ i, cf X b w x g * ⟪y' i, (T (s i)).R.σ g.mat (y i)⟫_ℂ := funext fun g => by
        rw [hy _ g.mem, Finset.mul_sum]
      rw [e, integral_finsetSum _ fun i _ => integrable_mul_coef hI _ _ _]
      refine ⟨integrable_finsetSum _ fun i _ => integrable_mul_coef hI _ _ _, Finset.sum_eq_zero fun i _ => ?_⟩
      obtain ⟨-, p, hp, hpx⟩ := exists_pr hX hD hm (T (s i)) b hws (y i)
      rw [← hpx, hx _ p hp]
      simp
    have h1 : ∀ g : GM k r, ⟪w, X.2.R.σ g.mat w⟫_ℂ * star ⟪(x c : X.2.R.H), X.2.R.σ g.mat w⟫_ℂ =
        ∑ b, cf X b w x g * (⟪w, X.2.R.σ g.mat w⟫_ℂ * X.1.ρ g.mat c b) := fun g => by
      have h2 : X.1.ρ g.mat * X.1.ρ (g⁻¹).mat = 1 := by
        rw [← hX.mul _ g.mem _ (g⁻¹).mem, ← MG.mat_mul, mul_inv_cancel]; exact hX.one
      rw [← inner_inv]
      simp only [cf_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h3 : ∀ d, ∑ b, X.1.ρ (g⁻¹).mat b d * ⟪w, X.2.R.σ (g⁻¹).mat (x d)⟫_ℂ *
          (⟪w, X.2.R.σ g.mat w⟫_ℂ * X.1.ρ g.mat c b) = (1 : Matrix X.1.ι X.1.ι ℂ) c d *
            (⟪w, X.2.R.σ g.mat w⟫_ℂ * ⟪w, X.2.R.σ (g⁻¹).mat (x d)⟫_ℂ) := fun d => by
        rw [← h2, Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp only [h3, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 := hS w w w (x c)
    simp only [h1] at h2
    rw [integral_finsetSum _ fun b _ => (h0 b).1] at h2
    simp only [(h0 _).2, Finset.sum_const_zero] at h2
    have := (div_eq_zero_iff.1 h2.symm).resolve_right (by exact_mod_cast he.ne')
    exact (mul_eq_zero.1 this).resolve_left fun h => hw0 (inner_self_eq_zero.1 h)
  have h4 : ∀ g ∈ GG k r, ∀ d, ⟪w, X.2.R.σ g (x d)⟫_ℂ = 0 := by
    intro g hg d
    have h5 := key (act X g x) fun s p hp => by
      rw [← LinearMap.comp_apply, hp.equiv g hg, LinearMap.comp_apply, hx s p hp, map_zero]
    simp only [act_coe X hg, inner_sum, inner_smul_right] at h5
    have h2 : X.1.ρ g⁻¹ * X.1.ρ g = 1 := by
      rw [← hX.mul _ ((hGG k r).2.2.2 g hg).1 _ hg, mul_eq_one_comm.1 ((hGG k r).2.2.2 g hg).2]; exact hX.one
    have h6 : X.1.ρ g *ᵥ (fun d => ⟪w, X.2.R.σ g (x d)⟫_ℂ) = 0 := funext h5
    have h7 := congrArg (X.1.ρ g⁻¹ *ᵥ ·) h6
    simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mulVec_zero] at h7
    exact congrFun h7 d
  funext d
  refine Subtype.ext ?_
  obtain ⟨ε, μ, hDS⟩ := hσ
  let V : Submodule ℂ X.2.R.H :=
    { carrier := {z | ∀ g ∈ GG k r, ⟪w, X.2.R.σ g z⟫_ℂ = 0}
      add_mem' := fun ha hb g hg => by rw [map_add, inner_add_right, ha g hg, hb g hg, add_zero]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun a z hz g hg => by rw [map_smul, inner_smul_right, hz g hg, mul_zero] }
  have hcl : IsClosed (V : Set X.2.R.H) := by
    have : (V : Set X.2.R.H) = ⋂ g ∈ GG k r, {z | ⟪w, X.2.R.σ g z⟫_ℂ = 0} := by ext z; simp [V]
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (continuous_const.inner (X.2.R.σ g).continuous) continuous_const
  rcases CompanionTheory.LimBd.SchurHpk.isIrredOn_of_ds hDS.2 V hcl (fun a ha z hz g hg => by
    rw [← X.2.repOn.apply_mul hg ha]; exact hz _ (X.2.repOn.mul_mem _ hg _ ha)) with h | h
  · have : (x d : X.2.R.H) ∈ V := fun g hg => h4 g hg d
    rwa [h, Submodule.mem_bot] at this
  · have : w ∈ V := by rw [h]; trivial
    have h8 := this 1 X.2.repOn.one_mem
    rw [X.2.repOn.map_one] at h8
    exact absurd (inner_self_eq_zero.1 h8) hw0
end CompanionTheory.D.gk.FinalFormK
