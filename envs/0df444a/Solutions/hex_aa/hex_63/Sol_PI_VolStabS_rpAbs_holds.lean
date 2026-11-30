-- Prove2me | solution 1 for PI.VolStabS.rpAbs_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:36:51.248278+00:00
-- url     : https://prove2.me/submissions/fa022c2b-5c2b-4122-aee2-7a4e8f880be2

import Mathlib
import Definitions.hex_18.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
import Definitions.hex_d2.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_8f.Thm_PI_VolStabS_RPA_hasProd_ind
import Theorems.hex_58.hex_f9.Thm_PI_VolStabS_RPA_kap_ae
import Theorems.hex_f1.hex_3a.Thm_PI_VolStabS_RPA_kap_eval_null
import Theorems.hex_51.hex_2a.Thm_PI_VolStabS_RPA_kap_integral
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Filter Finset PI.VolStabS.RPA
open scoped NNReal ENNReal
namespace PI.VolStabS
theorem _root_.solution : RPAbs := by
  intro ι _ W _ m _ L hL hLfin hTail
  classical
  refine ⟨Measure.sum fun S : Finset ι => kap m L S, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.sum_apply_eq_zero]
    intro S
    refine measure_mono_null ?_ (ae_iff.1 (kap_ae hL S))
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro h
    apply hx
    refine Filter.eventually_cofinite.2 ((S.finite_toSet).subset ?_)
    intro i hi
    by_contra hiS
    exact hi ((h i).2 hiS)
  · intro i C hC hCm
    rw [Measure.sum_apply_eq_zero]
    intro S
    apply kap_eval_null hC.compl
    simp only [mu]
    split_ifs
    · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hCm.le)
    · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hCm.le)
  · intro f hfi hf
    obtain ⟨T0, hT0⟩ : ∃ T0 : Finset ι, ∀ i ∉ T0, f i = (L i).indicator 1 :=
      ⟨(Filter.eventually_cofinite.1 hf).toFinset, fun i hi => by simpa using hi⟩
    have hsub : ∀ (S : Finset ι) (x : (i : ι) → W i), (∀ i, i ∉ S → x i ∈ L i) →
        Function.mulSupport (fun i => f i (x i)) ⊆ ↑(S ∪ T0) := by
      intro S x hx i hi
      by_contra hni
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hni
      apply hi
      show f i (x i) = 1
      rw [hT0 i hni.2]
      simp [hx i hni.1]
    have hA : ∀ S : Finset ι, (fun x : (i : ι) → W i => ∏ᶠ i, f i (x i)) =ᵐ[kap m L S]
        fun x => ∏ i ∈ S ∪ T0, f i (x i) := by
      intro S
      filter_upwards [kap_ae hL S] with x hx
      exact finprod_eq_prod_of_mulSupport_subset _ (hsub S x fun i hi => (hx i).2 hi)
    have hZ : ∀ S : Finset ι, ¬ S ⊆ T0 →
        (fun x : (i : ι) → W i => ∏ᶠ i, f i (x i)) =ᵐ[kap m L S] 0 := by
      intro S hS
      obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.1 hS
      filter_upwards [kap_ae hL S] with x hx
      refine finprod_eq_zero (fun i => f i (x i)) j ?_
        ((S ∪ T0).finite_toSet.subset (hsub S x fun i hi => (hx i).2 hi))
      rw [hT0 j hjT]
      simp [(hx j).1 hjS]
    have hint : ∀ S : Finset ι, Integrable (fun x : (i : ι) → W i => ∏ᶠ i, f i (x i)) (kap m L S) :=
      fun S => (kap_integral hLfin hTail Finset.subset_union_left f hfi).1.congr (hA S).symm
    have hI : ∀ S : Finset ι, ∫ x, ∏ᶠ i, f i (x i) ∂kap m L S =
        if S ⊆ T0 then (∏ i ∈ T0, ∫ w, f i w ∂mu m L S i) * ((tl m L T0 : ℝ) : ℂ) else 0 := by
      intro S
      split_ifs with h
      · rw [integral_congr_ae (hA S), Finset.union_eq_right.2 h]
        exact (kap_integral hLfin hTail h f hfi).2
      · rw [integral_congr_ae (hZ S h)]
        simp
    have hρint : Integrable (fun x : (i : ι) → W i => ∏ᶠ i, f i (x i))
        (Measure.sum fun S => kap m L S) := by
      refine integrable_sum_measure hint (summable_of_ne_finset_zero (s := T0.powerset) ?_)
      intro S hS
      rw [Finset.mem_powerset] at hS
      have h0 : (fun x : (i : ι) → W i => ‖∏ᶠ i, f i (x i)‖) =ᵐ[kap m L S] fun _ => (0 : ℝ) :=
        (hZ S hS).mono fun x hx => by simp only [Pi.zero_apply] at hx; simp [hx]
      rw [integral_congr_ae h0, integral_zero]
    have hsum : HasSum (fun S : Finset ι => ∫ x, ∏ᶠ i, f i (x i) ∂kap m L S)
        (∑ S ∈ T0.powerset, (∏ i ∈ T0, ∫ w, f i w ∂mu m L S i) * ((tl m L T0 : ℝ) : ℂ)) := by
      have h : HasSum (fun S : Finset ι => ∫ x, ∏ᶠ i, f i (x i) ∂kap m L S)
          (∑ S ∈ T0.powerset, ∫ x, ∏ᶠ i, f i (x i) ∂kap m L S) :=
        hasSum_sum_of_ne_finset_zero (fun S hS => by rw [hI S, if_neg (by simpa using hS)])
      convert h using 1
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hI S, if_pos (Finset.mem_powerset.1 hS)]
    have hval : ∫ x, ∏ᶠ i, f i (x i) ∂(Measure.sum fun S => kap m L S) =
        (∏ i ∈ T0, ∫ w, f i w ∂m i) * ((tl m L T0 : ℝ) : ℂ) := by
      rw [(hasSum_integral_measure hρint).unique hsum, ← Finset.sum_mul]
      congr 1
      rw [show (∏ i ∈ T0, ∫ w, f i w ∂m i) =
          ∏ i ∈ T0, ((∫ w in (L i)ᶜ, f i w ∂m i) + ∫ w in L i, f i w ∂m i) from
        Finset.prod_congr rfl fun i _ => by rw [add_comm, integral_add_compl (hL i) (hfi i)],
        Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powerset] at hS
      rw [← Finset.prod_sdiff hS, mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [mu, hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [mu, (Finset.mem_sdiff.1 hi).2]
    refine ⟨hρint, ?_⟩
    rw [hval]
    have h1 : HasProd (fun i => if i ∈ T0 then ∫ w, f i w ∂m i else 1)
        (∏ i ∈ T0, ∫ w, f i w ∂m i) := by
      convert hasProd_prod_of_ne_finset_one (s := T0)
        (f := fun i => if i ∈ T0 then ∫ w, f i w ∂m i else 1) (fun i hi => if_neg hi) using 1
      all_goals first | infer_instance | exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
    have h2 : HasProd (fun i => (((({i | i ∉ T0} : Set ι).mulIndicator (am m L) i : ℝ≥0) : ℝ) : ℂ))
        ((tl m L T0 : ℝ) : ℂ) :=
      (hasProd_ind hTail T0).map ((Complex.ofRealHom.toMonoidHom).comp NNReal.toRealHom.toMonoidHom)
        (Complex.continuous_ofReal.comp NNReal.continuous_coe)
    convert h1.mul h2 using 1
    funext i
    by_cases hi : i ∈ T0
    · simp [hi, Set.mulIndicator_apply]
    · have hind : ∫ w, (L i).indicator (1 : W i → ℂ) w ∂m i = (((m i) (L i)).toReal : ℂ) := by
        rw [show (1 : W i → ℂ) = fun _ => (1 : ℂ) from rfl, integral_indicator_const _ (hL i)]
        simp [Measure.real]
      rw [hT0 i hi, hind]
      simp only [hi, if_false, one_mul, Set.mulIndicator_apply, Set.mem_setOf_eq, not_false_eq_true,
        if_true, am, ENNReal.coe_toNNReal_eq_toReal]
end PI.VolStabS
