-- Prove2me | solution 1 for GlobalTheory.Mean4O.AgreePf.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:42.779137+00:00
-- url     : https://prove2.me/submissions/5e26ebc4-2230-40f7-a76f-790b2a7fb5c1

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_Mean4O_AgreePf_one_le_log
import Theorems.hex_0c.hex_96.Thm_GlobalTheory_Mean4O_AgreePf_comb_transfer
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_fe.hex_a3.Thm_GlobalTheory_T_exp_and_log_power_le_linear
import Theorems.hex_66.hex_8e.Thm_GlobalTheory_T_mixed_integral_continuity_estimate
import Theorems.hex_ee.hex_3f.Thm_GlobalTheory_T_mixed_integral_tail_bound_exists
import Theorems.hex_e9.hex_d0.Thm_GlobalTheory_T_top_intersection_difference_formula
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.AgreePf
namespace GlobalTheory.Mean4O.AgreePf
theorem _root_.solution {e : ℕ} (M : Man e) {ι : Type} [Fintype ι] {N : ℕ} (F : An M ι N) (j : ℕ) (hR : F.FamR j)
    (hS : F.FamS) (Λ : ℝ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C : ℝ, ∀ (K : Calc M) (v : K.V) (u : ι → Fin N → ℝ) (s : ℝ),
      Dom u → ‖u‖ ≤ Λ → 0 < s → s ≤ s₀ →
      (∀ g, M.Smooth g → ∀ σ, LeviEq (M.A σ) (K.c1 (v + K.ar g) σ) (F.form u s g σ)) →
      M.Smooth (F.phS u s) ∧ ∀ R : ℝ, Real.exp 2 ≤ R → ((s ^ 2)⁻¹) ^ 2 ≤ R →
        |K.top (v + K.ar (F.phS u s)) - K.top (v + K.ar (F.phR R u))| ≤ C * s := by
  obtain ⟨K₁, h1⟩ := hR Λ
  obtain ⟨s₁, hs₁, K₂, h2⟩ := hS Λ
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k : ℝ, 0 ≤ k ∧ K₁ ≤ k ∧ K₂ ≤ k :=
    ⟨max 0 (max K₁ K₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  choose Ct hCt using fun σ => GlobalTheory.T.mixed_integral_tail_bound_exists e (M.X σ) (M.A σ) (M.Z σ) (M.r σ) (M.Om σ) (M.bd σ) k
  obtain ⟨C', hC'⟩ := GlobalTheory.T.exp_and_log_power_le_linear (e + 1)
  refine ⟨min s₁ (1 / 2), lt_min hs₁ (by norm_num),
    (e + 1) * (M.κ * ∑ σ, (3 * k) ^ e * (2 * k * |Ct σ| + 3 * k * (|Ct σ| * C'))), ?_⟩
  intro K v u s hu hΛ hs hs0 hlev
  have hs1 : s ≤ s₁ := hs0.trans (min_le_left _ _)
  have hs2 : s ≤ 1 / 2 := hs0.trans (min_le_right _ _)
  have huL : DomL j u := fun τ a b hab _ => hu τ a b (by rw [Fin.le_def]; omega)
  have H2 := h2 u hu hΛ s hs hs1
  have smS : M.Smooth (F.phS u s) := fun σ => (H2 σ).1
  refine ⟨smS, fun R hR2 hRs => ?_⟩
  have H1 := h1 u huL hΛ s ⟨hs.le, by linarith⟩ R hR2
  have smR : M.Smooth (F.phR R u) := fun σ => (H1 σ).1
  set g : M.Fun := F.phS u s - F.phR R u with hg
  have smg : M.Smooth g := fun σ l => ContDiffOn.sub (smS σ l) (smR σ l)
  have hv : v + K.ar (F.phS u s) = v + K.ar (F.phR R u) + K.ar g := by
    rw [hg, map_sub]; abel
  set ℓ : ℝ := (s ^ 2)⁻¹ with hℓ
  have hℓs : ℓ * s ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hℓ0 : 0 < ℓ := by positivity
  have hss : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hℓ4 : 4 ≤ ℓ := by nlinarith
  have hℓe : Real.exp 1 ≤ ℓ := by have := Real.exp_one_lt_d9; linarith
  have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos 2) hR2
  have hsq : ℓ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hRs
  have hRinv : 1 / R ≤ s := by
    rw [div_le_iff₀ hR0]
    have : 1 ≤ s * ℓ := by nlinarith
    nlinarith
  have hlog : Real.log ℓ = 2 * Real.log (1 / s) := by
    rw [hℓ, one_div, ← inv_pow, Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
  have hnum := (hC' s hs (by linarith)).2
  have hnum0 : 0 ≤ Real.log ℓ ^ (e + 1) / ℓ := by rw [hlog]; positivity
  have term : ∀ (i : ℕ) σ, |mInt (M.A σ) (fun l : Fin e => (if (l : ℕ) < i then
      K.c1 (v + K.ar (F.phR R u) + K.ar g) else K.c1 (v + K.ar (F.phR R u))) σ) (g σ)| ≤
      (3 * k) ^ e * (2 * k * |Ct σ| + 3 * k * (|Ct σ| * C')) * s := by
    intro i σ
    refine (GlobalTheory.T.mixed_integral_continuity_estimate e (M.X σ) (M.A σ) (M.Z σ) (M.r σ) (M.Om σ) (M.bd σ) k (Ct σ) hk0 (hCt σ) _ (g σ)
      (2 * k * s) (3 * k) ℓ ?_ (st_smooth_continuous _ (smg σ)) (by positivity) (by positivity) hℓe ?_ ?_).trans ?_
    · intro l
      split_ifs
      · rw [← hv]
        exact comb_transfer (M.bd σ) hk2 (K.firstChern_isPotential _ σ) (hlev _ smS σ) (H2 σ).2.2.1
      · exact comb_transfer (M.bd σ) hk1 (K.firstChern_isPotential _ σ) (hlev _ smR σ) (H1 σ).2.1
    · intro x hx hr
      have a1 := ((H1 σ).2.2 x hx).2 (hr.trans hsq)
      have a2 := ((H2 σ).2.2.2 x).2 hx
      have a3 := a2.2 hr
      have a4 : K₁ / R ≤ k * s := by
        calc K₁ / R ≤ k / R := by gcongr
          _ = k * (1 / R) := by ring
          _ ≤ k * s := by gcongr
      have a5 : K₂ * s ≤ k * s := by gcongr
      have a6 := abs_le.1 (a1.trans a4)
      have a7 : 0 ≤ k * s := by positivity
      show |F.phS u s σ x - F.phR R u σ x| ≤ _
      rw [abs_le]
      constructor <;> linarith [a2.1, a6.1, a6.2]
    · intro x hx hr
      have a1 := ((H1 σ).2.2 x hx).1
      have a2 := ((H2 σ).2.2.2 x).1
      have a3 := one_le_log (M.bd σ) hx
      have a4 : Real.log ℓ ≤ Real.log (M.r σ x) := Real.log_le_log hℓ0 hr
      have a5 : K₁ * Real.log (M.r σ x) ≤ k * Real.log (M.r σ x) := by gcongr
      have a6 : K₂ * Real.log (1 / s) ≤ k * Real.log (M.r σ x) := by
        calc K₂ * Real.log (1 / s) ≤ k * Real.log (1 / s) := by gcongr
          _ ≤ k * Real.log (M.r σ x) := mul_le_mul_of_nonneg_left (by linarith) hk0
      have a7 : k ≤ k * Real.log (M.r σ x) := le_mul_of_one_le_right hk0 a3
      have a8 := abs_le.1 (a1.trans a5)
      show |F.phS u s σ x - F.phR R u σ x| ≤ _
      rw [abs_le]
      constructor <;> linarith [a2.1, a2.2, a8.1, a8.2]
    · rw [mul_assoc ((3 * k) ^ e)]
      gcongr
      have b1 : Ct σ * Real.log ℓ ^ (e + 1) / ℓ ≤ |Ct σ| * (C' * s) := by
        rw [mul_div_assoc]
        exact mul_le_mul (le_abs_self _) hnum hnum0 (abs_nonneg _)
      have b2 : 2 * k * s * Ct σ ≤ 2 * k * s * |Ct σ| := by gcongr; exact le_abs_self _
      have b3 : 3 * k * (Ct σ * Real.log ℓ ^ (e + 1) / ℓ) ≤ 3 * k * (|Ct σ| * (C' * s)) := by gcongr
      nlinarith
  rw [hv, GlobalTheory.T.top_intersection_difference_formula e M K _ g smg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    ((M.κ * ∑ σ, (3 * k) ^ e * (2 * k * |Ct σ| + 3 * k * (|Ct σ| * C'))) * s) fun i _ => ?_).trans ?_
  · unfold Man.int
    rw [abs_mul, abs_of_pos M.κ_pos, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ M.κ_pos.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => term i σ)
  · rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
end GlobalTheory.Mean4O.AgreePf
