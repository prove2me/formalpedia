-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:57:22.044466+00:00
-- url     : https://prove2.me/submissions/d7aa4910-4c40-4278-b471-fa7eecc55f0e

import Theorems.hex_82.hex_fa.Thm_ParallelDiffusionLB_NearIsotropic_infra_informationLevel_pos_lip

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

private lemma F12_c_facts (m γ : ℝ) (hm : 2 ≤ m) (hγ : 0 < γ) (hmg : Real.sqrt 2 * γ ≤ m) :
    let c := Real.sqrt (1 - γ ^ 2 / m ^ 2)
    0 < c ∧ c ≤ 1 ∧ c ^ 2 = 1 - γ ^ 2 / m ^ 2 ∧ 2 * γ ^ 2 ≤ m ^ 2 ∧ 1 / 2 ≤ c ^ 2 := by
  intro c
  have hm0 : 0 < m := by linarith
  have h2 : 2 * γ ^ 2 ≤ m ^ 2 := by
    have h := mul_le_mul hmg hmg (by positivity) (by linarith)
    have : Real.sqrt 2 * γ * (Real.sqrt 2 * γ) = 2 * γ ^ 2 := by
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); nlinarith
    nlinarith
  have ha : γ ^ 2 / m ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have ha0 : 0 ≤ γ ^ 2 / m ^ 2 := by positivity
  have hcs : c ^ 2 = 1 - γ ^ 2 / m ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_, hcs, h2, by rw [hcs]; linarith⟩
  rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)

private lemma F12_lip_terms (m γ τ : ℝ) (hm : 2 ≤ m) (hγ : 0 < γ) (hmg : Real.sqrt 2 * γ ≤ m)
    (hτ : γ ≤ τ) :
    2 * |1 / τ ^ 2 - 1 / (τ * Real.sqrt (1 - γ ^ 2 / m ^ 2)) ^ 2| +
      2 * |1 / τ - 1 / (τ * Real.sqrt (1 - γ ^ 2 / m ^ 2))| ≤ 4 / m := by
  obtain ⟨hc0, hc1, hcs, h2, hch⟩ := F12_c_facts m γ hm hγ hmg
  set c := Real.sqrt (1 - γ ^ 2 / m ^ 2)
  have hm0 : 0 < m := by linarith
  have hτ0 : 0 < τ := by linarith
  set a := γ ^ 2 / m ^ 2 with ha
  have hcc : c ^ 2 ≤ c := by nlinarith
  -- first term
  have e1 : |1 / τ ^ 2 - 1 / (τ * c) ^ 2| = a / (τ ^ 2 * c ^ 2) := by
    rw [abs_sub_comm, abs_of_nonneg]
    · field_simp; rw [hcs]; ring
    · rw [sub_nonneg]; apply one_div_le_one_div_of_le (by positivity)
      rw [mul_pow]; nlinarith [sq_nonneg τ]
  have b1 : a / (τ ^ 2 * c ^ 2) ≤ 2 / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ha]
    have : γ ^ 2 / m ^ 2 * m ^ 2 = γ ^ 2 := by field_simp
    have hτγ : γ ^ 2 ≤ τ ^ 2 := by nlinarith
    nlinarith [mul_le_mul hτγ hch (by norm_num) (by positivity)]
  have e2 : |1 / τ - 1 / (τ * c)| = (1 - c) / (τ * c) := by
    rw [abs_sub_comm, abs_of_nonneg]
    · field_simp
    · rw [sub_nonneg]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have b2 : (1 - c) / (τ * c) ≤ 1 / m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- (1-c) m ≤ τ c ; 1-c ≤ a = γ²/m², and γ ≤ m c
    have h1c : 1 - c ≤ a := by rw [ha]; nlinarith
    have hγc : γ ≤ m * c := by
      have : γ ^ 2 ≤ (m * c) ^ 2 := by rw [mul_pow]; nlinarith
      nlinarith [sq_nonneg (γ - m * c), sq_nonneg (γ + m*c), mul_pos hm0 hc0]
    have : a * m = γ ^ 2 / m := by rw [ha]; field_simp
    have hγm : γ ^ 2 / m ≤ γ * c := by
      rw [div_le_iff₀ hm0]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1c hm0.le, mul_le_mul_of_nonneg_right hτ hc0.le]
  rw [e1, e2]
  have : 2 / m ^ 2 ≤ 1 / m := by
    rw [div_le_div_iff₀ (by positivity) hm0]; nlinarith
  have h4 : 2 * (2 / m ^ 2) + 2 * (1 / m) ≤ 4 / m := by
    have : 4 / m = 2 * (1/m) + 2 * (1/m) := by ring
    linarith
  linarith

private lemma F12_logδ (d P : ℕ) (ρ : ℝ) (hd : 2 ≤ d) (hP : 1 ≤ P) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10) :
    4 ≤ Real.log (1 / hidingBudget d P ρ) := by
  unfold hidingBudget
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he : Real.exp 4 ≤ 81 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := by gcongr; linarith
      _ = 81 := by norm_num
  have : (81:ℝ) ≤ 1 / (ρ ^ 2 / (100 * P * d ^ 3)) := by
    rw [one_div_div, le_div_iff₀ (by positivity)]
    have h3 : (8:ℝ) ≤ d ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hd' 3; norm_num at this; linarith
    have hρ2 : ρ ^ 2 ≤ 1/100 := by nlinarith
    nlinarith [mul_le_mul hP' h3 (by norm_num) (by positivity)]
  linarith

private lemma F12_key (m α α' H A s Lδ τ : ℝ) (hm : m ≠ 0) :
    α' + H / m + A - (m * α - s / τ - Lδ - 1) / m =
      (α' - α) + H / m + A + s / τ / m + (Lδ + 1) / m := by
  field_simp; ring

private lemma F12_width (m H u c τ γ s Lδ α α' r8 : ℝ) (hm0 : 0 < m) (hγ : 0 < γ) (hτ : γ ≤ τ)
    (hc0 : 0 < c) (hu0 : 0 ≤ u) (hr8 : r8 ≤ 3) (hr8' : r8 ≤ 4 * c) (hr80 : 0 ≤ r8)
    (hs : s ≤ m * (r8 * u)) (hA : α' - α ≤ H / m) (hLδ : Lδ ≤ H) (hH1 : 1 ≤ H) :
    α' + H / m + (r8 * u) / (τ * c) - (m * α - s / τ - Lδ - 1) / m ≤
      (4 + 7 / γ) * (u + H / m) := by
  have hτ0 : 0 < τ := by linarith
  have hB1 : (r8 * u) / (τ * c) ≤ 4 * u / γ := by
    rw [div_le_div_iff₀ (by positivity) hγ]
    have e1 : r8 * u * γ ≤ 4 * c * u * γ := by
      have := mul_le_mul_of_nonneg_right hr8' hu0
      exact mul_le_mul_of_nonneg_right this hγ.le
    have e2 : 4 * c * u * γ ≤ 4 * u * (τ * c) := by
      have h0 : 0 ≤ 4 * c * u := by positivity
      have := mul_le_mul_of_nonneg_left hτ h0
      linarith
    linarith
  have hB2 : s / τ / m ≤ 3 * u / γ := by
    have hs3 : s ≤ m * (3 * u) :=
      le_trans hs (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr8 hu0) hm0.le)
    have e : s / τ / m = (s / m) / τ := by ring
    rw [e]
    have hsm : s / m ≤ 3 * u := by rw [div_le_iff₀ hm0]; linarith
    calc (s / m) / τ ≤ (3 * u) / τ := div_le_div_of_nonneg_right hsm hτ0.le
      _ ≤ 3 * u / γ := div_le_div_of_nonneg_left (by positivity) hγ hτ
  have hB3 : (Lδ + 1) / m ≤ 2 * (H / m) := by
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hm0.le; linarith
  have key : α' + H / m + (r8 * u) / (τ * c) - (m * α - s / τ - Lδ - 1) / m =
      (α' - α) + H / m + (r8 * u) / (τ * c) + s / τ / m + (Lδ + 1) / m := by
    field_simp; ring
  rw [key]
  have hHm0 : 0 ≤ H / m := by positivity
  have h7 : 4 * u / γ + 3 * u / γ = (7 / γ) * u := by ring
  have : 0 ≤ 7 / γ := by positivity
  nlinarith

theorem solution (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d m B P : ℕ, 2 ≤ m → 1 ≤ B → 1 ≤ P →
    Real.sqrt 2 * γ ≤ m → m ≤ d → B ≤ d →
    ∀ ε ρ H : ℝ, 0 < ε → ε ≤ 1 → 0 < ρ → ρ ≤ 1/10 →
    LargeH d m B P γ ε ρ H → ∀ τ : ℝ, γ ≤ τ →
      lowerRate d m B P ε ρ τ ≤ informationLevel m τ ∧
      informationLevel m τ ≤ upperRate m γ H τ ∧
      upperRate m γ H τ - lowerRate d m B P ε ρ τ ≤ C * transitionScale m H := by
  refine ⟨4 + 7 / γ, by positivity, ?_⟩
  intro d m B P hm hB hP hmg hmd hBd ε ρ H hε hε1 hρ hρ1 hH τ hτ
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hτ0 : 0 < τ := by linarith
  obtain ⟨hc0, hc1, hcs, h2, hch⟩ := F12_c_facts (m:ℝ) γ hmR hγ hmg
  set c := Real.sqrt (1 - γ ^ 2 / (m:ℝ) ^ 2) with hcdef
  have hlip := (infra_informationLevel_pos_lip m (by omega)).2 τ (τ * c) hτ0 (by positivity)
  have hterms := F12_lip_terms (m:ℝ) γ τ hmR hγ hmg hτ
  have hdiff : |informationLevel m τ - informationLevel m (τ * c)| ≤ 4 / m := by
    rw [← hcdef] at hterms; linarith
  obtain ⟨hH1, hHδ, hHζ, -⟩ := hH
  have hlogδ := F12_logδ d P ρ (le_trans hm hmd) hP hρ hρ1
  have hH4 : 4 ≤ H := le_trans hlogδ hHδ
  have hH0 : 0 ≤ H := by linarith
  -- gate budget monotone
  have hζγ : 0 < gateBudget m B ε ρ γ := by
    unfold gateBudget localBudget
    have : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    apply lt_min (by positivity); positivity
  have hζτ : gateBudget m B ε ρ γ ≤ gateBudget m B ε ρ τ := by
    unfold gateBudget
    apply min_le_min le_rfl
    have : γ ^ 2 ≤ τ ^ 2 := by nlinarith
    gcongr
  have hlogζ : Real.log (1 / gateBudget m B ε ρ τ) ≤ H := by
    refine le_trans ?_ hHζ
    rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hζγ hζτ
  have hδ0 : 0 ≤ Real.log (1 / hidingBudget d P ρ) := by linarith
  set α := informationLevel m τ
  set α' := informationLevel m (τ * c)
  set s := Real.sqrt (8 * m * Real.log (1 / gateBudget m B ε ρ τ))
  set Lδ := Real.log (1 / hidingBudget d P ρ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hnn : nearbyNoise m γ τ = τ * c := rfl
  unfold lowerRate upperRate cutoff transitionScale
  rw [hnn]
  set u := Real.sqrt (H / m)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hsq8 : Real.sqrt (8 * H / m) = Real.sqrt 8 * u := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
  have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h8' : Real.sqrt 8 ≤ 4 * c := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs : s ≤ m * (Real.sqrt 8 * u) := by
    have : m * (Real.sqrt 8 * u) = Real.sqrt (8 * m * H) := by
      rw [show (8:ℝ) * m * H = (8 * (H / m)) * m ^ 2 by field_simp]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hm0.le]; ring
    rw [this]; apply Real.sqrt_le_sqrt; nlinarith
  have hHm : 4 / (m:ℝ) ≤ H / m := div_le_div_of_nonneg_right hH4 hm0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hm0]
    have : 0 ≤ s / τ := by positivity
    nlinarith
  · have : 0 ≤ Real.sqrt (8 * H / m) / (τ * c) := by positivity
    have := (abs_le.1 hdiff).2
    linarith
  · -- width
    have hA : α' - α ≤ H / m := by have := (abs_le.1 hdiff).1; linarith
    rw [hsq8]
    exact F12_width (m:ℝ) H u c τ γ s Lδ α α' (Real.sqrt 8) hm0 hγ hτ hc0 hu0 h8 h8'
      (Real.sqrt_nonneg _) hs hA hHδ hH1
