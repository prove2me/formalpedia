-- Prove2me | solution 1 for BanditExpDesign.ec_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:19:54.957199+00:00
-- url     : https://prove2.me/submissions/5313ea8e-9b30-4ec1-8582-689c32d8a745

import Mathlib
import Definitions.hex_0e.hex_e4.Def_StochasticBandit
import Definitions.hex_cf.hex_0b.Def_BanditPolicy
import Definitions.hex_e3.hex_92.Def_BanditExpDesign_EXP3EG

open MeasureTheory ProbabilityTheory BanditAlgorithm

namespace BanditExpDesign

lemma ec7_gap {K n : ℕ} {α δ : ℝ} (h : BanditHistory K n) (s : ℕ) (hs : s ≤ n)
    (a b : Fin K) (ha : a ∈ (runState α δ h s).1) (hb : b ∈ (runState α δ h s).1) :
    learningRate K δ s * (runState α δ h s).2 b ≤
      learningRate K δ s * (runState α δ h s).2 a + 2 := by
  cases s with
  | zero => simp [runState, initState]
  | succ s =>
    have hsn : s < n := by omega
    rw [runState, dif_pos hsn] at ha hb ⊢
    set st := runState α δ h s
    set obs := h ⟨s, hsn⟩
    set R' : Fin K → ℝ := fun c =>
      st.2 c + if c = obs.1 then obs.2 / statePropensity K α δ s st c else 0 with hR'
    have hR2 : (stateStep K α δ s st obs).2 = R' := rfl
    have hA : (stateStep K α δ s st obs).1 = st.1.filter (fun c =>
        ¬ (activeMax st.1 R' - R' c > 2 * Real.sqrt (constC K δ * ((s + 1 : ℕ) : ℝ)))) := rfl
    rw [hR2]
    rw [hA, Finset.mem_filter] at ha hb
    have hne : st.1.Nonempty := ⟨b, hb.1⟩
    have hmax : R' b ≤ activeMax st.1 R' := by
      simp only [activeMax, dif_pos hne]
      exact Finset.le_sup' R' hb.1
    have hgap : R' b - R' a ≤ 2 * Real.sqrt (constC K δ * ((s + 1 : ℕ) : ℝ)) := by
      have := ha.2
      rw [gt_iff_lt, not_lt] at this
      linarith
    set q := Real.sqrt (constC K δ * ((s + 1 : ℕ) : ℝ))
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hlr : learningRate K δ (s + 1) = 1 / q := rfl
    rw [hlr]
    rcases hq.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [← sub_le_iff_le_add', ← mul_sub, one_div_mul_eq_div, div_le_iff₀ hpos]
      linarith

end BanditExpDesign

open BanditExpDesign in
theorem solution {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ : δ < 2 / Real.exp 1) {n : ℕ} (h : BanditHistory K n) (t : ℕ)
    (ht1 : 1 ≤ t) (htn : t ≤ n + 1) (a : Fin K) (ha : a ∈ activeSet α δ h t) :
    1 / propensity α δ h t a ≤ constC' K := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [activeSet, propensity, Nat.add_sub_cancel] at ha ⊢
  have hs : s ≤ n := by omega
  set st := runState α δ h s
  have hne : st.1.Nonempty := ⟨a, ha⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  set ε := learningRate K δ s
  set m := 1 - (st.1ᶜ.card : ℝ) * exploreProb K α (s + 1)
  have hm : 1 / (K : ℝ) ≤ m := active_mass_lower hα.1 s st.1 hne
  set W := ∑ a' ∈ st.1, Real.exp (ε * st.2 a')
  have hWpos : 0 < W := Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have hW : W ≤ (K : ℝ) * (Real.exp (ε * st.2 a) * Real.exp 2) := by
    calc W ≤ ∑ _a' ∈ st.1, Real.exp (ε * st.2 a) * Real.exp 2 := by
          apply Finset.sum_le_sum
          intro b hb
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (ec7_gap h s hs a b ha hb)
      _ = (st.1.card : ℝ) * (Real.exp (ε * st.2 a) * Real.exp 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (Real.exp (ε * st.2 a) * Real.exp 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_le_univ st.1
          simp only [Fintype.card_fin] at this
          exact_mod_cast this
  have hp : statePropensity K α δ s st a = m * Real.exp (ε * st.2 a) / W := by
    simp only [statePropensity, if_pos ha, m, ε, W]
  rw [hp]
  have hE := Real.exp_pos (ε * st.2 a)
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [one_div_div, div_le_iff₀ (mul_pos hmpos hE)]
  unfold constC'
  have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he2]
  have hKm : 1 ≤ (K : ℝ) * m := by
    rw [div_le_iff₀ hKpos] at hm; linarith
  have he : 0 < Real.exp 2 := Real.exp_pos _
  calc W ≤ (K : ℝ) * (Real.exp (ε * st.2 a) * Real.exp 2) := hW
    _ ≤ (K : ℝ) * (Real.exp (ε * st.2 a) * Real.exp 2) * ((K : ℝ) * m) :=
        le_mul_of_one_le_right (by positivity) hKm
    _ ≤ (K : ℝ) ^ 2 * (1 + Real.exp 2) * (m * Real.exp (ε * st.2 a)) := by
        have : 0 ≤ (K : ℝ) ^ 2 * m * Real.exp (ε * st.2 a) := by positivity
        nlinarith
