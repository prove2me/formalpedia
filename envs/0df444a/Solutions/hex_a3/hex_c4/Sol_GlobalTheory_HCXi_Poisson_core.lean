-- Prove2me | solution 1 for GlobalTheory.HCXi.Poisson.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:00:34.061805+00:00
-- url     : https://prove2.me/submissions/ae65f6b0-bda5-4405-b7e1-4d6fd3ba1bc8

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Theorems.hex_b0.hex_7e.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_pos__cd71fe275010
import Theorems.hex_39.hex_e7.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888
import Theorems.hex_27.hex_b6.Thm_P2M_GlobalTheory_HCXi_Poisson_continuous_sqLen__4b72de8e7072
import Theorems.hex_8e.hex_56.Thm_GlobalTheory_HCXi_Poisson_mul_mem_GV
import Theorems.hex_ba.hex_23.Thm_GlobalTheory_HCXi_Poisson_mulVec_ne_zero
import Theorems.hex_23.hex_a0.Thm_GlobalTheory_HCXi_Poisson_exists_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.Poisson
namespace GlobalTheory.HCXi.Poisson
theorem _root_.solution (k r : ℕ) (μK : Measure (Mt k r)) (x : Fin (2 * r + k + 1) → ℂ) (hK : IsKMeas k r μK)
    (hx0 : herm (Hpk k r) x x = 0) (hx1 : sqLen x = 1) (g : Mat k r) (hg : g ∈ GV k r)
    (m : Measure (Fin (2 * r + k + 1) → ℂ)) [SFinite m] (d : ℝ)
    (hae : ∀ᵐ v ∂m, v ≠ 0 ∧ herm (Hpk k r) v v = 0)
    (hhom : ∀ s : ℝ, 0 < s → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ v, f (s * sqLen v) ∂m) = ENNReal.ofReal (s ^ d) * ∫⁻ v, f (sqLen v) ∂m)
    (h0 : (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ 0)
    (htop : (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ ∞)
    (hinv : ∀ g ∈ GV k r, (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen (g *ᵥ v))) ∂m) =
      ∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) :
    (∫⁻ κ : Mt k r, ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ d) ∂μK) = 1 := by
  haveI : IsProbabilityMeasure μK := ⟨hK.2⟩
  set Γ := ∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m with hΓ
  have hmem : ∀ᵐ κ : Mt k r ∂μK, Matrix.of κ ∈ Kset k r := hK.1.conc
  have hx : x ≠ 0 := by
    rintro rfl
    simp [sqLen] at hx1
  have hcg : Continuous fun κ : Mt k r => g * Matrix.of κ :=
    continuous_const.matrix_mul (continuous_id (X := Mat k r))
  have hcs : Continuous fun p : Mt k r × (Fin (2 * r + k + 1) → ℂ) =>
      sqLen ((g * Matrix.of p.1) *ᵥ p.2) :=
    continuous_sqLen'.comp ((hcg.comp continuous_fst).matrix_mulVec continuous_snd)
  have hcx : Continuous fun κ : Mt k r => sqLen ((g * Matrix.of κ) *ᵥ x) :=
    continuous_sqLen'.comp (hcg.matrix_mulVec continuous_const)
  have hm1 : Measurable fun p : Mt k r × (Fin (2 * r + k + 1) → ℂ) =>
      ENNReal.ofReal (Real.exp (-sqLen ((g * Matrix.of p.1) *ᵥ p.2))) :=
    (Real.continuous_exp.comp hcs.neg).measurable.ennreal_ofReal
  have hm2 : Measurable fun p : Mt k r × (Fin (2 * r + k + 1) → ℂ) =>
      ENNReal.ofReal (Real.exp (-(sqLen ((g * Matrix.of p.1) *ᵥ x) * sqLen p.2))) :=
    (Real.continuous_exp.comp ((hcx.comp continuous_fst).mul
      (continuous_sqLen'.comp continuous_snd)).neg).measurable.ennreal_ofReal
  have e1 : Γ = ∫⁻ κ : Mt k r, ∫⁻ v,
      ENNReal.ofReal (Real.exp (-sqLen ((g * Matrix.of κ) *ᵥ v))) ∂m ∂μK := by
    rw [lintegral_congr_ae (g := fun _ => Γ)]
    · simp
    · filter_upwards [hmem] with κ hκ using hinv _ (mul_mem_GV hg hκ.1)
  have e2 : ∀ᵐ v ∂m, (∫⁻ κ : Mt k r,
      ENNReal.ofReal (Real.exp (-sqLen ((g * Matrix.of κ) *ᵥ v))) ∂μK) =
      ∫⁻ κ : Mt k r, ENNReal.ofReal (Real.exp (-(sqLen ((g * Matrix.of κ) *ᵥ x) * sqLen v))) ∂μK := by
    filter_upwards [hae] with v hv
    obtain ⟨a, ha, c, hc, hv'⟩ := exists_translate hx0 hx1 hv.2
    have hr : Measurable (rmulF a) := by
      have : Continuous (rmulF a) := (continuous_id (X := Mat k r)).matrix_mul continuous_const
      exact this.measurable
    have hf : Measurable fun κ : Mt k r =>
        ENNReal.ofReal (Real.exp (-(sqLen ((g * Matrix.of κ) *ᵥ x) * sqLen v))) :=
      (Real.continuous_exp.comp (hcx.mul continuous_const).neg).measurable.ennreal_ofReal
    conv_rhs => rw [← hK.1.right a ha]
    rw [lintegral_map hf hr]
    refine lintegral_congr fun κ => ?_
    have : Matrix.of (rmulF a κ) = Matrix.of κ * a := rfl
    rw [this, ← hc, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec x _ a, mul_comm _ (Complex.normSq c), ← sqLen_smul',
      ← Matrix.mulVec_smul, ← hv']
  have e3 : ∀ᵐ κ : Mt k r ∂μK,
      (∫⁻ v, ENNReal.ofReal (Real.exp (-(sqLen ((g * Matrix.of κ) *ᵥ x) * sqLen v))) ∂m) =
      ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ d) * Γ := by
    filter_upwards [hmem] with κ hκ
    exact hhom _ (sqLen_pos' (mulVec_ne_zero (mul_mem_GV hg hκ.1) hx))
      (fun t => ENNReal.ofReal (Real.exp (-t)))
      (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have e4 : Γ = (∫⁻ κ : Mt k r, ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ d) ∂μK) * Γ := by
    calc Γ = _ := e1
      _ = _ := lintegral_lintegral_swap hm1.aemeasurable
      _ = _ := lintegral_congr_ae e2
      _ = _ := (lintegral_lintegral_swap hm2.aemeasurable).symm
      _ = _ := lintegral_congr_ae e3
      _ = _ := lintegral_mul_const' _ _ htop
  have e5 : (∫⁻ κ : Mt k r, ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ d) ∂μK) * Γ = 1 * Γ := by
    rw [one_mul, ← e4]
  exact (ENNReal.mul_left_inj h0 htop).mp e5
end GlobalTheory.HCXi.Poisson
