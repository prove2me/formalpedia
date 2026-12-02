-- Prove2me | solution 1 for NashAmplification.Filtering.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:40:29.308868+00:00
-- url     : https://prove2.me/submissions/da50e7ed-fb4e-4a59-9caa-38660e44c5a8

import Definitions.hex_b4.hex_23.Def_NashAmplification_Filtering_Filter

open scoped BigOperators
noncomputable section

set_option autoImplicit false
open scoped BigOperators
open NashAmplification.Filtering

private theorem a179_combin_phi_clamp (h : ℝ) (hh : 0 < h) (v θ : ℝ) :
    phi h v θ = max 0 (min 1 ((v - θ) / h)) := by
  unfold phi
  split_ifs with hle hlt
  · have hd : (v - θ) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    rw [min_eq_right (hd.trans zero_le_one), max_eq_left hd]
  · have hd0 : 0 ≤ (v - θ) / h := div_nonneg (by linarith) hh.le
    have hd1 : (v - θ) / h ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
    rw [min_eq_right hd1, max_eq_right hd0]
  · have hd1 : 1 ≤ (v - θ) / h := (le_div_iff₀ hh).mpr (by linarith)
    rw [min_eq_left hd1, max_eq_right zero_le_one]

private theorem a179_combin_phi_bounds (h : ℝ) (hh : 0 < h) (v θ : ℝ) :
    0 ≤ phi h v θ ∧ phi h v θ ≤ 1 := by
  rw [a179_combin_phi_clamp h hh]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem a179_combin_filter_properties {Z : Type} [Fintype Z]
    (q h : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h)
    (ρ w v : Z → ℝ) (hw : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ z, v z ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < mass ρ w) :
    IsLeast (thresholdSet q h ρ w v) (threshold q h ρ w v) ∧
    (∀ z, 0 ≤ filterWeights q h ρ w v z ∧
      filterWeights q h ρ w v z ≤ w z ∧ w z ≤ 1) ∧
    mass ρ (filterWeights q h ρ w v) = q * mass ρ w := by
  classical
  let F : ℝ → ℝ := fun θ => mass ρ (fun z => w z * phi h (v z) θ)
  have hcont : Continuous F := by
    dsimp [F, mass]
    simp_rw [a179_combin_phi_clamp h hh]
    fun_prop
  have hleft : F (-h) = mass ρ w := by
    apply Finset.sum_congr rfl
    intro z hz
    have h0 : ¬ v z ≤ -h := by linarith [(hv z).1]
    have h1 : ¬ v z < -h + h := by linarith [(hv z).1]
    simp only [phi, if_neg h0, if_neg h1, mul_one]
  have hright : F 1 = 0 := by
    simp [F, mass, phi, (hv _).2]
  have htarget : q * mass ρ w ∈ Set.Icc (F 1) (F (-h)) := by
    rw [hleft, hright]
    constructor <;> nlinarith [hq.1, hq.2]
  have hne : (thresholdSet q h ρ w v).Nonempty := by
    obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc' (by linarith : -h ≤ (1 : ℝ))
      hcont.continuousOn htarget
    exact ⟨θ, hθ, heq⟩
  have hclosed : IsClosed (thresholdSet q h ρ w v) := by
    exact isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hbelow : BddBelow (thresholdSet q h ρ w v) :=
    ⟨-h, fun θ hθ => hθ.1.1⟩
  have hleast : IsLeast (thresholdSet q h ρ w v) (threshold q h ρ w v) :=
    hclosed.isLeast_csInf hne hbelow
  refine ⟨hleast, ?_, hleast.1.2⟩
  intro z
  rcases a179_combin_phi_bounds h hh (v z) (threshold q h ρ w v) with ⟨h0, h1⟩
  exact ⟨mul_nonneg (hw z).1 h0, mul_le_of_le_one_right (hw z).1 h1, (hw z).2⟩

theorem solution {Z : Type} [Fintype Z] (q h : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hh : 0 < h) (ρ w v : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hw : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ z, v z ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 < mass ρ w) (v₀ : ℝ) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (L : Finset Z) (hL : (1-q) * mass ρ w < ∑ z ∈ L, ρ z * w z)
    (hgap : ∀ z ∈ L, h < v₀ - v z) :
    phi h v₀ (threshold q h ρ w v) = 1 := by
  classical
  obtain ⟨hleast, hweights, hmass⟩ :=
    a179_combin_filter_properties q h hq hh ρ w v hw hv hm
  let θ := threshold q h ρ w v
  have hθ : θ + h ≤ v₀ := by
    by_contra hcontra
    have hθ0 : v₀ - h < θ := by linarith
    have hz (z : Z) (hzL : z ∈ L) : filterWeights q h ρ w v z = 0 := by
      have hvθ : v z ≤ θ := by linarith [hgap z hzL]
      change w z * phi h (v z) θ = 0
      simp only [phi, if_pos hvθ, mul_zero]
    have hsum : (∑ z ∈ L, ρ z * w z) ≤
        ∑ z, ρ z * (w z - filterWeights q h ρ w v z) := by
      calc
        _ = ∑ z ∈ L, ρ z * (w z - filterWeights q h ρ w v z) := by
          apply Finset.sum_congr rfl
          intro z hzL
          rw [hz z hzL, sub_zero]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
          (fun z hzuniv hzL => mul_nonneg (hρ z) (sub_nonneg.mpr (hweights z).2.1))
    have heq : (∑ z, ρ z * (w z - filterWeights q h ρ w v z)) =
        mass ρ w - q * mass ρ w := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact congrArg (fun t => mass ρ w - t) hmass
    rw [heq] at hsum
    nlinarith [hL]
  have h0 : ¬ v₀ ≤ θ := by linarith
  have h1 : ¬ v₀ < θ + h := not_lt.mpr hθ
  change (if v₀ ≤ θ then (0 : ℝ) else if v₀ < θ + h then (v₀ - θ) / h else 1) = 1
  rw [if_neg h0, if_neg h1]
