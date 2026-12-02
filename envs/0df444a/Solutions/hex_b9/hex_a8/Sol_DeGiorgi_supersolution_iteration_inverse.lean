-- Prove2me | solution 1 for DeGiorgi.supersolution_iteration_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:24:02.853349+00:00
-- url     : https://prove2.me/submissions/3e0206ed-e311-45bc-8f3a-74c66d91d805

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
import Theorems.hex_7b.hex_82.Thm_DeGiorgi_moserExponentSeq_succ
import Theorems.hex_84.hex_2a.Thm_DeGiorgi_moserExponentSeq_zero
import Theorems.hex_71.hex_e0.Thm_DeGiorgi_moserRadius_le_one
import Theorems.hex_88.hex_d7.Thm_DeGiorgi_moserRadius_pos
import Theorems.hex_ce.hex_b1.Thm_DeGiorgi_moserRadius_succ_lt
import Theorems.hex_39.hex_08.Thm_DeGiorgi_moserRadius_zero
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_ab.hex_70.Thm_DeGiorgi_supersolution_preMoser_inverse
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ n : ℕ,
      IntegrableOn (fun x => |(u x)⁻¹| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormInv (d := d) (u := u) p₀ n ≤
          (∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i) *
            superIterNormInv (d := d) (u := u) p₀ 0 := by
  intro n
  induction n with
  | zero =>
    constructor
    · -- Base case: moserRadius 0 = 1 and moserExponentSeq _ _ 0 = p₀
      rwa [moserExponentSeq_zero, moserRadius_zero]
    · -- Product over empty range is 1
      simp
  | succ n ihn =>
    obtain ⟨hInt_n, hbound_n⟩ := ihn
    let p_n := moserExponentSeq d p₀ n
    have hp_n : 0 < p_n := moserExponentSeq_pos hd hp₀ n
    -- Apply the one-step inverse-power bound
    have hpre :=
      supersolution_preMoser_inverse hd A (p := p_n)
        (r := moserRadius (n + 1)) (s := moserRadius n)
        hp_n (moserRadius_pos (n + 1)) (moserRadius_succ_lt n)
        (moserRadius_le_one n) hu_pos hsuper
        (by simpa [p_n] using hInt_n)
    obtain ⟨hInt_succ, hNorm_succ⟩ := hpre
    refine ⟨?_, ?_⟩
    · -- Integrability: convert moserChi * p_n to p_{n+1}
      have heq : moserChi d * p_n = moserExponentSeq d p₀ (n + 1) := by
        rw [moserExponentSeq_succ]
      rwa [heq] at hInt_succ
    · -- Bound: multiply step bound with inductive hypothesis
      have heq_norm : superIterNormInv (d := d) (u := u) p₀ (n + 1) =
          (∫ x in Metric.ball (0 : E) (moserRadius (n + 1)),
            |(u x)⁻¹| ^ (moserChi d * p_n) ∂volume) ^
              (1 / (moserChi d * p_n)) := by
        simp [superIterNormInv, superIterIntegralInv, p_n, moserExponentSeq_succ]
      have heq_step : superStepConstInv (d := d) A p₀ n =
          ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
            (A.1.Λ * (p_n / (1 + p_n)) ^ 2 + 1)) ^ (1 / p_n) := by
        simp [superStepConstInv, p_n]
      have hstep_nonneg : 0 ≤ superStepConstInv (d := d) A p₀ n := by
        rw [heq_step]
        apply Real.rpow_nonneg
        apply mul_nonneg
        · exact div_nonneg
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d)))
            (sq_nonneg _)
        · nlinarith [A.1.Λ_nonneg, sq_nonneg (p_n / (1 + p_n))]
      -- The one-step bound gives:
      --   ‖u⁻¹‖_{n+1} ≤ step_n * ‖u⁻¹‖_n
      have hstep_bound :
          superIterNormInv (d := d) (u := u) p₀ (n + 1) ≤
            superStepConstInv (d := d) A p₀ n *
              superIterNormInv (d := d) (u := u) p₀ n := by
        rw [heq_norm, heq_step]
        simpa [superIterNormInv, superIterIntegralInv, p_n] using hNorm_succ
      -- Combine with IH
      calc superIterNormInv (d := d) (u := u) p₀ (n + 1)
          ≤ superStepConstInv (d := d) A p₀ n *
              superIterNormInv (d := d) (u := u) p₀ n := hstep_bound
        _ ≤ superStepConstInv (d := d) A p₀ n *
              ((∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i) *
                superIterNormInv (d := d) (u := u) p₀ 0) := by
            exact mul_le_mul_of_nonneg_left hbound_n hstep_nonneg
        _ = (∏ i ∈ Finset.range (n + 1), superStepConstInv (d := d) A p₀ i) *
              superIterNormInv (d := d) (u := u) p₀ 0 := by
            rw [Finset.prod_range_succ]
            ring
end DeGiorgi
