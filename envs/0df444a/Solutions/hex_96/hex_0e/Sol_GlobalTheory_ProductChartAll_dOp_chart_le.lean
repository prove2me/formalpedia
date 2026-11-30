-- Prove2me | solution 1 for GlobalTheory.ProductChartAll.dOp_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:53.406447+00:00
-- url     : https://prove2.me/submissions/abba7f93-73f5-468e-ac95-605c0f03ad47

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_98.Thm_GlobalTheory_ProductChart_exists_deriv_prod
import Theorems.hex_f4.hex_dc.Thm_GlobalTheory_ProductChart_ip_apply
import Theorems.hex_ff.hex_9d.Thm_GlobalTheory_ProductChart_ip_self
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_ProductChart_norm_mul_sub_one_le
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ProductChartAll
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.ProductChartAll
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {s : ℝ} {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0) (hs : 0 ≤ s)
    (hn : Real.exp (2 * n ^ 2 * s) ≤ 2) (a a' : UJ ε) (t t' : Fin (n ^ 2) → ℝ)
    (ht : ∀ i, |t i| ≤ s) (ht' : ∀ i, |t' i| ≤ s)
    (ha : uMat a = (List.ofFn fun i => NormedSpace.exp ((t i : ℂ) • E i)).prod)
    (ha' : uMat a' = (List.ofFn fun i => NormedSpace.exp ((t' i : ℂ) • E i)).prod) :
    dOp (uMat (a * a'⁻¹)) ≤ Real.log 2 := by
  classical

  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hTc : Continuous (T : Matrix (Fin n) (Fin n) ℂ → _) :=
    LinearMap.continuous_of_finiteDimensional T.toAlgEquiv.toLinearEquiv.toLinearMap

  have hEn : ∀ i, ‖T (E i)‖ ≤ 1 := by
    intro i
    have hF : ‖E i‖ = 1 := by
      have h2 : ‖E i‖ ^ 2 = 1 := by
        rw [← GlobalTheory.ProductChart.ip_self, GlobalTheory.ProductChart.ip_apply, hE i i, if_pos rfl]
      nlinarith [norm_nonneg (E i)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have hv : T (E i) v = WithLp.toLp 2 (E i *ᵥ WithLp.ofLp v) := rfl
    rw [hv, ← Matrix.frobenius_norm_replicateCol (ι := Unit), Matrix.replicateCol_mulVec, one_mul]
    calc ‖E i * Matrix.replicateCol Unit (WithLp.ofLp v)‖
        ≤ ‖E i‖ * ‖Matrix.replicateCol Unit (WithLp.ofLp v)‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖v‖ := by rw [hF, one_mul, Matrix.frobenius_norm_replicateCol]

  have himg : ∀ (u : UJ ε) (x : Fin (n ^ 2) → ℝ),
      uMat u = (List.ofFn fun i => NormedSpace.exp ((x i : ℂ) • E i)).prod →
      T (uMat u) = (List.ofFn fun i => NormedSpace.exp
        ((ContinuousLinearMap.proj i : (Fin (n ^ 2) → ℝ) →L[ℝ] ℝ) x • T (E i))).prod := by
    intro u x hu
    rw [hu, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply]
    calc T (NormedSpace.exp ((x i : ℂ) • E i)) = NormedSpace.exp (T ((x i : ℂ) • E i)) :=
          NormedSpace.map_exp T hTc _
      _ = NormedSpace.exp (x i • T (E i)) := by rw [map_smul, Complex.coe_smul]
  obtain ⟨-, B, hB, hBn, -, -, -⟩ := GlobalTheory.ProductChart.exists_deriv_prod hs t' (n ^ 2) (fun i => T (E i))
    (fun i => ContinuousLinearMap.proj i) hEn ht'
  obtain ⟨-, -, -, -, hPn, -, -⟩ := GlobalTheory.ProductChart.exists_deriv_prod hs t (n ^ 2) (fun i => T (E i))
    (fun i => ContinuousLinearMap.proj i) hEn ht
  rw [← himg a' t' ha'] at hB
  rw [← himg a t ha] at hPn

  have hmul : uMat (a * a'⁻¹) = uMat a * uMat a'⁻¹ := rfl
  have hr : uMat a' * uMat a'⁻¹ = 1 := by
    first
      | exact Units.mul_inv (a' : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      | simp [uMat]
  have hinv : T (uMat a'⁻¹) = B := by
    calc T (uMat a'⁻¹) = (B * T (uMat a')) * T (uMat a'⁻¹) := by rw [hB, one_mul]
      _ = B * T (uMat a' * uMat a'⁻¹) := by rw [map_mul, mul_assoc]
      _ = B := by rw [hr, map_one, mul_one]
  have hprod : T (uMat (a * a'⁻¹)) = T (uMat a) * B := by rw [hmul, map_mul, hinv]
  have hclose := GlobalTheory.ProductChart.norm_mul_sub_one_le hPn hBn
  rw [← hprod, ← Real.exp_add] at hclose
  have hnorm : ‖T (uMat (a * a'⁻¹))‖ ≤ 2 := by
    have h1 : ‖(1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have h3 : ‖T (uMat (a * a'⁻¹))‖ ≤
        ‖T (uMat (a * a'⁻¹)) - 1‖ + ‖(1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖ := by
      simpa using norm_add_le (T (uMat (a * a'⁻¹)) - 1) 1
    have h4 : ((n ^ 2 : ℕ) : ℝ) * s + ((n ^ 2 : ℕ) : ℝ) * s = 2 * n ^ 2 * s := by push_cast; ring
    rw [h4] at hclose
    linarith
  have hd : dOp (uMat (a * a'⁻¹)) = Real.log ‖T (uMat (a * a'⁻¹))‖ := by
    unfold dOp
    rfl
  rw [hd]
  rcases (norm_nonneg (T (uMat (a * a'⁻¹)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Real.log_nonneg one_le_two
  · exact Real.log_le_log h0 hnorm
end GlobalTheory.ProductChartAll
