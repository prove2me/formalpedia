-- Prove2me | solution 1 for LeJEPA.insufficiency_of_K_moments
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T17:29:08.850174+00:00
-- url     : https://prove2.me/submissions/faaf83ef-5ec1-40c3-987f-5cbb1dec0cf5

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

open ProbabilityTheory

theorem solution (K : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ (∀ k ≤ K, Integrable (fun x => x ^ k) P) ∧
      ∑ k ∈ Finset.Icc 1 K, c k * (rawMoment k P - rawMoment k (ProbabilityTheory.gaussianReal 0 1)) ^ 2 = 0 ∧
      P ≠ ProbabilityTheory.gaussianReal 0 1 := by
  classical
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  have hpow : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) γ := by
    intro k
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((k : ℕ) : ℝ≥0∞) (by simp)).integrable_norm_pow'
    refine h.mono (measurable_id.pow_const k).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp
  let I : Fin (K + 2) → Set ℝ := fun j => Set.Ico ((j : ℕ) : ℝ) ((j : ℕ) + 1)
  have hI : ∀ j, MeasurableSet (I j) := fun j => measurableSet_Ico
  let M : Matrix (Fin (K + 1)) (Fin (K + 2)) ℝ := fun k j => ∫ x in I j, x ^ (k : ℕ) ∂γ
  obtain ⟨a, ha0, haM⟩ : ∃ a : Fin (K + 2) → ℝ, a ≠ 0 ∧ M *ᵥ a = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (Matrix.toLin' M) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      by_contra hne
      exact hcon a hne (by simpa using ha)
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp at this
  let g : ℝ → ℝ := fun x => ∑ j, a j * (I j).indicator (fun _ => (1 : ℝ)) x
  set B : ℝ := ∑ j, |a j| with hBdef
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgB : ∀ x, |g x| ≤ B := by
    intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    by_cases hx : x ∈ I j <;> simp [hx, Set.indicator]
  set ε : ℝ := 1 / (2 * (B + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεB : ε * B ≤ 1 / 2 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let f : ℝ → ℝ := fun x => 1 + ε * g x
  have hεg : ∀ x, |ε * g x| ≤ 1 / 2 := by
    intro x
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hgB x) hε.le).trans hεB
  have hf_ge : ∀ x, 1 / 2 ≤ f x := fun x => by
    have := abs_le.mp (hεg x); simp only [f]; linarith [this.1]
  have hf_le : ∀ x, f x ≤ 3 / 2 := fun x => by
    have := abs_le.mp (hεg x); simp only [f]; linarith [this.2]
  have hg_meas : Measurable g := by
    apply Finset.measurable_sum
    intro j _
    exact (measurable_const.indicator (hI j)).const_mul _
  have hf_meas : Measurable f := (hg_meas.const_mul ε).const_add 1
  let P : Measure ℝ := γ.withDensity (fun x => ENNReal.ofReal (f x))
  have hd_meas : Measurable fun x => ENNReal.ofReal (f x) := hf_meas.ennreal_ofReal
  have hd_top : ∀ᵐ x ∂γ, ENNReal.ofReal (f x) < ∞ := Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hint_g : ∀ k : Fin (K + 1), ∫ x, x ^ (k : ℕ) * g x ∂γ = 0 := by
    intro k
    have hrew : ∀ x, x ^ (k : ℕ) * g x = ∑ j, a j * (I j).indicator (fun x => x ^ (k : ℕ)) x := by
      intro x
      simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hx : x ∈ I j
      · simp [hx, mul_comm]
      · simp [hx]
    simp_rw [hrew]
    rw [integral_finsetSum _ (fun j _ => ((hpow k).indicator (hI j)).const_mul _)]
    simp_rw [integral_const_mul, integral_indicator (hI _)]
    have := congrFun haM k
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this
  have hgi : ∀ k : ℕ, Integrable (fun x => x ^ k * g x) γ := by
    intro k
    refine Integrable.mono' ((hpow k).norm.const_mul B)
      ((measurable_id.pow_const k).mul hg_meas).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgB x) (norm_nonneg _)
  have hmom : ∀ k : ℕ, k ≤ K → Integrable (fun x => x ^ k) P ∧ ∫ x, x ^ k ∂P = ∫ x, x ^ k ∂γ := by
    intro k hk
    have hfk : ∀ x, x ^ k * f x = x ^ k + ε * (x ^ k * g x) := fun x => by simp only [f]; ring
    have hk' : Integrable (fun x => x ^ k * f x) γ := by
      simp_rw [hfk]
      exact (hpow k).add ((hgi k).const_mul ε)
    constructor
    · rw [integrable_withDensity_iff hd_meas hd_top]
      refine hk'.congr (Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (by linarith [hf_ge x] : 0 ≤ f x)]
    · rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_top]
      have : ∀ x, (ENNReal.ofReal (f x)).toReal • x ^ k = x ^ k + ε * (x ^ k * g x) := by
        intro x
        rw [ENNReal.toReal_ofReal (by linarith [hf_ge x]), smul_eq_mul, mul_comm, hfk]
      simp_rw [this]
      have h0 : ∫ x, x ^ k * g x ∂γ = 0 := hint_g ⟨k, by omega⟩
      rw [integral_add (hpow k) ((hgi k).const_mul ε), integral_const_mul, h0, mul_zero, add_zero]
  have hP1 : P Set.univ = 1 := by
    obtain ⟨hi, he⟩ := hmom 0 (Nat.zero_le _)
    simp only [pow_zero] at hi he
    have : IsFiniteMeasure P := (integrable_const_iff.mp hi).resolve_left one_ne_zero
    rw [integral_const, integral_const] at he
    simp only [smul_eq_mul, mul_one, probReal_univ] at he
    exact (ENNReal.toReal_eq_one_iff _).mp he
  have hne : P ≠ γ := by
    intro hPγ
    obtain ⟨j0, hj0⟩ : ∃ j, a j ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (funext h)
    have hgI : ∀ x ∈ I j0, f x = 1 + ε * a j0 := by
      intro x hx
      simp only [f, g]
      rw [Finset.sum_eq_single j0]
      · simp [hx]
      · intro j _ hj
        have : x ∉ I j := by
          intro hxj
          apply hj
          simp only [I, Set.mem_Ico] at hx hxj
          apply Fin.ext
          have h1 : ((j : ℕ) : ℝ) < ((j0 : ℕ) : ℝ) + 1 := by linarith [hxj.1, hx.2]
          have h2 : ((j0 : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith [hx.1, hxj.2]
          have h1' : (j : ℕ) < (j0 : ℕ) + 1 := by exact_mod_cast h1
          have h2' : (j0 : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h2
          omega
        simp [this]
      · simp
    have hPI : P (I j0) = ENNReal.ofReal (1 + ε * a j0) * γ (I j0) := by
      rw [withDensity_apply _ (hI j0),
        setLIntegral_congr_fun (hI j0) (fun x hx => by rw [hgI x hx]), setLIntegral_const]
    rw [hPγ] at hPI
    have hpos : γ (I j0) ≠ 0 := by
      intro h0
      have hac : (volume : Measure ℝ) ≪ γ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
      have := hac h0
      simp [I, Real.volume_Ico] at this
    have hfin : γ (I j0) ≠ ∞ := measure_ne_top _ _
    have h1 : ENNReal.ofReal (1 + ε * a j0) = 1 := by
      exact (ENNReal.mul_eq_right hpos hfin).mp hPI.symm
    have hx0 : ((j0 : ℕ) : ℝ) ∈ I j0 := by simp [I]
    have hnn : 0 ≤ 1 + ε * a j0 := by rw [← hgI _ hx0]; linarith [hf_ge ((j0 : ℕ) : ℝ)]
    have h2 : 1 + ε * a j0 = 1 := by
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at this
    have h3 : ε * a j0 = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact hε.ne' h
    · exact hj0 h
  refine ⟨P, ⟨hP1⟩, fun k hk => (hmom k hk).1, ?_, hne⟩
  apply Finset.sum_eq_zero
  intro k hk
  have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
  have : rawMoment k P = rawMoment k γ := (hmom k hkK).2
  rw [this, sub_self]
  simp
