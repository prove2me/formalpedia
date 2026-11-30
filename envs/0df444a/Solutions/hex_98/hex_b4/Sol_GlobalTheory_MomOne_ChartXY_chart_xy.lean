-- Prove2me | solution 1 for GlobalTheory.MomOne.ChartXY.chart_xy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:13.151871+00:00
-- url     : https://prove2.me/submissions/ab5a70c4-1405-439d-8f80-de553d1a67af

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_MomOne_ChartXY_IntLt_add
import Theorems.hex_0a.hex_4b.Thm_GlobalTheory_MomOne_ChartXY_IntLt_mul
import Theorems.hex_cd.hex_e2.Thm_GlobalTheory_MomOne_ChartXY_intLt_C
import Theorems.hex_31.hex_b4.Thm_GlobalTheory_MomOne_ChartXY_bd_iff
import Theorems.hex_90.hex_5d.Thm_GlobalTheory_MomOne_ChartXY_bd_w
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_MomOne_ChartXY_hat_add
import Theorems.hex_c5.hex_6c.Thm_GlobalTheory_MomOne_ChartXY_hat_mul
import Theorems.hex_46.hex_c2.Thm_GlobalTheory_MomOne_ChartXY_hat_congr
import Theorems.hex_63.hex_de.Thm_GlobalTheory_MomOne_ChartXY_hat_const
import Theorems.hex_7b.hex_19.Thm_GlobalTheory_MomOne_ChartXY_hat_pow
import Theorems.hex_cb.hex_a9.Thm_GlobalTheory_MomOne_ChartXY_homog_analytic
import Theorems.hex_ae.hex_aa.Thm_GlobalTheory_MomOne_ChartXY_homog_eq
import Theorems.hex_fd.hex_97.Thm_GlobalTheory_MomOne_ChartXY_hat_homog
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_83.hex_78.Thm_GlobalTheory_MomOne_sup_norm_laws
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow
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
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChartXY
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ChartXY
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ℓ : ℂ_[q]⟦X⟧), M.Chart ℓ → coeff 1 ℓ ≠ 0 ∧ ∃ v xs ys : ℂ_[q]⟦X⟧, Bd 1 v ∧ Bd 1 xs ∧ Bd 1 ys ∧ ‖constantCoeff v‖ = 1 ∧ ‖constantCoeff xs‖ = 1 ∧ ‖constantCoeff ys‖ = 1 ∧ hat M.ι ℓ M.u = X * v ∧ hat M.ι ℓ M.w * ys = -X ^ 3 ∧ xs = -v * ys ∧ ∀ (F : ℂ → ℂ) (A B : Polynomial ℂ) (k : ℕ), AnalyticAt ℂ F 0 → A.natDegree ≤ k → B.natDegree ≤ k → ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 → ∀ (D : Polynomial ℂ) (j : ℕ), D.natDegree ≤ j → (∀ᶠ z in 𝓝[≠] (0 : ℂ), F z * D.eval (M.x z) = G z * (A.eval (M.x z) + B.eval (M.x z) * M.y z)) → hat M.ι ℓ F * X ^ (2 * k + 3) * (∑ i ∈ Finset.range (j + 1), C (M.ι (D.coeff i)) * X ^ (2 * (j - i)) * xs ^ i) = hat M.ι ℓ G * X ^ (2 * j) * ∑ i ∈ Finset.range (k + 1), (C (M.ι (A.coeff i)) * X ^ (2 * (k - i) + 3) * xs ^ i + C (M.ι (B.coeff i)) * X ^ (2 * (k - i)) * xs ^ i * ys) := by
  rintro q _ M ℓ ⟨hok, hℓ, hU, hU1⟩
  obtain ⟨-, -, -, -, hu0, hw0, -, -, hs⟩ := GlobalTheory.MomOne.uw_elliptic_flow q M hok
  obtain ⟨hu, hw, -, -, hxy, heq⟩ := hs 0 (Or.inl (zero_mem _))
  obtain ⟨-, h₁, h₂, h₃, h₄, h₆, -⟩ := hok
  obtain ⟨-, -, -, hc0, hder, -⟩ := GlobalTheory.MomOne.TaylorRead.hat_laws q M.ι ℓ hℓ
  obtain ⟨hring, -, hinv, -⟩ := GlobalTheory.MomOne.sup_norm_laws q
  have hU0 : constantCoeff (hat M.ι ℓ M.u) = 0 := by rw [hc0, hu0, map_zero]
  have hW0 : constantCoeff (hat M.ι ℓ M.w) = 0 := by rw [hc0, hw0, map_zero]
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg (coeff 0) (hder M.u hu)
    rw [coeff_derivative, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      coeff_derivative] at this
    simp only [zero_add, h0, Nat.cast_zero, mul_one, zero_mul] at this
    rw [this] at hU1
    simp at hU1
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hU0
  have hvc : ∀ n, coeff n v = coeff (n + 1) (hat M.ι ℓ M.u) := fun n => by rw [hv, coeff_succ_X_mul]
  have hvB : Bd 1 v := fun n => by rw [hvc]; exact hU _
  have hv0 : ‖constantCoeff v‖ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hvc]; exact hU1
  have hv0' : constantCoeff v ≠ 0 := by
    intro h; rw [h] at hv0; simp at hv0
  have hvi : v * v⁻¹ = 1 := PowerSeries.mul_inv_cancel v hv0'
  have hviB : Bd 1 v⁻¹ := hinv v _ hvB hv0 hvi
  have hWeq : hat M.ι ℓ M.w = hat M.ι ℓ M.u * hat M.ι ℓ M.u * hat M.ι ℓ M.u + hat M.ι ℓ M.w *
      (C M.W.a₁ * hat M.ι ℓ M.u + C M.W.a₂ * hat M.ι ℓ M.u * hat M.ι ℓ M.u + C M.W.a₃ * hat M.ι ℓ M.w
        + C M.W.a₄ * hat M.ι ℓ M.u * hat M.ι ℓ M.w + C M.W.a₆ * hat M.ι ℓ M.w * hat M.ι ℓ M.w) := by
    have hc : ∀ a : ℂ_[q], C a = hat M.ι ℓ (fun _ => M.ι.symm a) := fun a => by
      rw [hat_const M.ι hℓ, RingEquiv.apply_symm_apply]
    simp only [hc]
    simp (disch := fun_prop) only [← hat_mul M.ι hℓ, ← hat_add M.ι hℓ]
    refine hat_congr M.ι hℓ hw (by fun_prop) ?_
    filter_upwards [nhdsWithin_le_nhds heq] with z hz
    linear_combination hz.1
  have hWB : Bd 1 (hat M.ι ℓ M.w) := bd_w h₁ h₂ h₃ h₄ h₆ hU hU0 hW0 hWeq
  set Q := C M.W.a₁ * hat M.ι ℓ M.u + C M.W.a₂ * hat M.ι ℓ M.u * hat M.ι ℓ M.u + C M.W.a₃ * hat M.ι ℓ M.w
        + C M.W.a₄ * hat M.ι ℓ M.u * hat M.ι ℓ M.w + C M.W.a₆ * hat M.ι ℓ M.w * hat M.ι ℓ M.w with hQ
  have hQ0 : constantCoeff Q = 0 := by simp [hQ, hU0, hW0]
  have hQB : Bd 1 Q := by
    rw [bd_iff] at hU hWB ⊢
    intro n
    exact (((((intLt_C h₁).mul (hU _)).add (((intLt_C h₂).mul (hU _)).mul (hU _))).add
      ((intLt_C h₃).mul (hWB _))).add (((intLt_C h₄).mul (hU _)).mul (hWB _))).add
      (((intLt_C h₆).mul (hWB _)).mul (hWB _))
  set ys := (C 1 + C (-1) * Q) * (v⁻¹ * v⁻¹ * v⁻¹) with hys
  have hysB : Bd 1 ys := by
    rw [bd_iff] at hQB hviB ⊢
    intro n
    exact ((intLt_C (by simp)).add ((intLt_C (by simp)).mul (hQB _))).mul
      (((hviB _).mul (hviB _)).mul (hviB _))
  have hys0 : ‖constantCoeff ys‖ = 1 := by
    simp [hys, hQ0, hv0]
  have hWys : hat M.ι ℓ M.w * ys = X ^ 3 := by
    have h1 : hat M.ι ℓ M.w * (1 - Q) = (X * v) ^ 3 := by
      rw [← hv]; linear_combination hWeq
    calc hat M.ι ℓ M.w * ys = hat M.ι ℓ M.w * (1 - Q) * v⁻¹ ^ 3 := by
          rw [hys, map_neg, map_one]; ring
      _ = X ^ 3 * (v * v⁻¹) ^ 3 := by rw [h1]; ring
      _ = X ^ 3 := by rw [hvi]; ring
  refine ⟨v, v * ys, -ys, hvB, ?_, fun n => by simpa using hysB n, hv0, ?_, by simpa using hys0, hv,
    by rw [mul_neg, hWys], by ring, ?_⟩
  · rw [bd_iff] at hvB hysB ⊢
    exact fun n => (hvB n).mul (hysB n)
  · rw [map_mul, norm_mul, hv0, hys0, mul_one]
  intro F A B k hF hA hB G hG D j hD h
  clear_value ys Q
  clear hs heq hder hring hinv
  have hAa := homog_analytic A k hu hw
  have hBa := homog_analytic B k hu hw
  have hDa := homog_analytic D j hu hw
  have key : hat M.ι ℓ F * hat M.ι ℓ (homog D j M.u M.w) * hat M.ι ℓ M.w ^ (k + 1)
      + hat M.ι ℓ G * hat M.ι ℓ M.w ^ j * hat M.ι ℓ (homog B k M.u M.w)
      = hat M.ι ℓ G * hat M.ι ℓ M.w ^ j * (hat M.ι ℓ (homog A k M.u M.w) * hat M.ι ℓ M.w) := by
    rw [← hat_pow M.ι hℓ hw, ← hat_pow M.ι hℓ hw]
    simp (disch := fun_prop) only [← hat_mul M.ι hℓ, ← hat_add M.ι hℓ]
    refine hat_congr M.ι hℓ (by fun_prop) (by fun_prop) ?_
    filter_upwards [h, hxy] with z hz ⟨_, _, hx, hy⟩
    rw [homog_eq hA hx, homog_eq hB hx, homog_eq hD hx]
    linear_combination M.w z ^ (j + k + 1) * hz
      + G z * M.w z ^ j * (B.eval (M.x z)) * M.w z ^ k * hy
  have eA := hat_homog M.ι hℓ A k hu hw hv hWys
  have eB := hat_homog M.ι hℓ B k hu hw hv hWys
  have eD := hat_homog M.ι hℓ D j hu hw hv hWys
  have hsum : ∑ i ∈ Finset.range (k + 1), (C (M.ι (A.coeff i)) * X ^ (2 * (k - i) + 3) * (v * ys) ^ i
      + C (M.ι (B.coeff i)) * X ^ (2 * (k - i)) * (v * ys) ^ i * -ys) =
      (∑ i ∈ Finset.range (k + 1), C (M.ι (A.coeff i)) * X ^ (2 * (k - i)) * (v * ys) ^ i) * X ^ 3
      - (∑ i ∈ Finset.range (k + 1), C (M.ι (B.coeff i)) * X ^ (2 * (k - i)) * (v * ys) ^ i) * ys := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  set SA := ∑ i ∈ Finset.range (k + 1), C (M.ι (A.coeff i)) * X ^ (2 * (k - i)) * (v * ys) ^ i
  set SB := ∑ i ∈ Finset.range (k + 1), C (M.ι (B.coeff i)) * X ^ (2 * (k - i)) * (v * ys) ^ i
  set SD := ∑ i ∈ Finset.range (j + 1), C (M.ι (D.coeff i)) * X ^ (2 * (j - i)) * (v * ys) ^ i
  have hX : (X : ℂ_[q]⟦X⟧) ^ (j + k) ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hX
  have key2 : hat M.ι ℓ F * (hat M.ι ℓ (homog D j M.u M.w) * ys ^ j) * (hat M.ι ℓ M.w * ys) ^ (k + 1)
      + hat M.ι ℓ G * (hat M.ι ℓ M.w * ys) ^ j * (hat M.ι ℓ (homog B k M.u M.w) * ys ^ k) * ys
      = hat M.ι ℓ G * (hat M.ι ℓ M.w * ys) ^ j * ((hat M.ι ℓ (homog A k M.u M.w) * ys ^ k)
        * (hat M.ι ℓ M.w * ys)) := by
    linear_combination ys ^ (j + k + 1) * key
  rw [eA, eB, eD, hWys] at key2
  linear_combination key2
end GlobalTheory.MomOne.ChartXY
