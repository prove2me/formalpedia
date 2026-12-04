-- Prove2me | solution 1 for ApprovalCore.HarmonicEntropy.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:31:37.267143+00:00
-- url     : https://prove2.me/submissions/46016fc6-979b-44c8-92e8-2dd4f34a4d00

import Mathlib
import Definitions.hex_59.hex_2b.Def_ApprovalCore_HarmonicEntropy_RobinHood

namespace ApprovalCore.HarmonicEntropy.Lemma51Aux

lemma waterLevel_eq_of {d : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (heq : (ℓ : ℝ) * t = ∑ j, posPart (x j - t)) :
    waterLevel ℓ x = t := by
  unfold waterLevel
  have hS : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ (ℓ : ℝ) * t = ∑ j, posPart (x j - t)} = {t} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hseq⟩
      have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : ∑ j, posPart (x j - t) ≤ ∑ j, posPart (x j - s) :=
          Finset.sum_le_sum fun j _ => max_le_max (by linarith) le_rfl
        nlinarith
      · have hle : ∑ j, posPart (x j - s) ≤ ∑ j, posPart (x j - t) :=
          Finset.sum_le_sum fun j _ => max_le_max (by linarith) le_rfl
        nlinarith
    · rintro rfl; exact ⟨ht, heq⟩
  rw [hS, csInf_singleton]

lemma exists_root {d : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin d)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (ℓ : ℝ) * t = ∑ j, posPart (x j - t) := by
  obtain ⟨hnn, hsum⟩ := hx
  have hle1 : ∀ j, x j ≤ 1 := fun j => by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
  let g : ℝ → ℝ := fun t => (ℓ : ℝ) * t - ∑ j, posPart (x j - t)
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [g, posPart]
    fun_prop
  have h0 : g 0 = -1 := by
    simp only [g, posPart, sub_zero, mul_zero, zero_sub]
    rw [← hsum]; congr 1; exact Finset.sum_congr rfl fun j _ => max_eq_left (hnn j)
  have h1 : g 1 = ℓ := by
    simp only [g, posPart, mul_one]
    rw [Finset.sum_eq_zero fun j _ => max_eq_right (by linarith [hle1 j]), sub_zero]
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg
    (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; constructor <;> linarith)
  exact ⟨t, ht, by simp only [g] at hgt; linarith⟩

/-- The generic argument: a level `T ≥ 0` with `∑ (x_j − T)+ = ℓ T` touched by some `x_j`. -/
lemma generic {d : ℕ} (x : Fin d → ℝ) (ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (heq : ∑ j, posPart (x j - T) = (ℓ : ℝ) * T) (hj : ∃ j, T ≤ x j) :
    IsGreatest {v : ℝ | ∃ S : Finset (Fin d), S.Nonempty ∧
        v = (∑ j ∈ S, x j) / ((S.card : ℝ) + (ℓ : ℝ))} T ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ ∑ j, posPart (x j - t) ≤ (ℓ : ℝ) * t} T := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨hT, heq.le⟩, ?_⟩⟩
  · obtain ⟨j0, hj0⟩ := hj
    set S := Finset.univ.filter (fun j => T ≤ x j)
    have hSne : S.Nonempty := ⟨j0, by simp [S, hj0]⟩
    refine ⟨S, hSne, ?_⟩
    have hpos : (0 : ℝ) < (S.card : ℝ) + ℓ := by
      have := Finset.card_pos.mpr hSne
      positivity
    have hsplit : ∑ j, posPart (x j - T) = ∑ j ∈ S, (x j - T) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => T ≤ x j)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun j => ¬ T ≤ x j)), add_zero]
      · exact Finset.sum_congr rfl fun j hj => by
          simp only [S, Finset.mem_filter] at hj; exact max_eq_left (by linarith [hj.2])
      · intro j hj
        simp only [Finset.mem_filter, not_le] at hj
        exact max_eq_right (by linarith [hj.2])
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at heq
    rw [eq_div_iff hpos.ne']
    linarith
  · rintro v ⟨S, hS, rfl⟩
    have hpos : (0 : ℝ) < (S.card : ℝ) + ℓ := by
      have := Finset.card_pos.mpr hS
      positivity
    rw [div_le_iff₀ hpos]
    have h1 : ∑ j ∈ S, x j ≤ ∑ j ∈ S, (T + posPart (x j - T)) :=
      Finset.sum_le_sum fun j _ => by unfold posPart; linarith [le_max_left (x j - T) 0]
    have h2 : ∑ j ∈ S, posPart (x j - T) ≤ ∑ j, posPart (x j - T) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => le_max_right _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  · rintro s ⟨hs, hsle⟩
    by_contra h
    push Not at h
    have hle : ∑ j, posPart (x j - T) ≤ ∑ j, posPart (x j - s) :=
      Finset.sum_le_sum fun j _ => max_le_max (by linarith) le_rfl
    obtain ⟨j, hj⟩ := hj
    have hsingle : posPart (x j - s) ≤ ∑ i, posPart (x i - s) :=
      Finset.single_le_sum (f := fun i => posPart (x i - s)) (fun i _ => le_max_right _ _)
        (Finset.mem_univ j)
    have hxs : x j - s ≤ posPart (x j - s) := le_max_left _ _
    have hℓ0 : (0 : ℝ) < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, zero_mul] at hsle
        linarith
      · exact_mod_cast h0
    nlinarith

end ApprovalCore.HarmonicEntropy.Lemma51Aux

open ApprovalCore.HarmonicEntropy.Lemma51Aux in
theorem solution {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ stdSimplex ℝ (Fin d)) (ℓ : ℕ) :
    IsGreatest {v : ℝ | ∃ S : Finset (Fin d), S.Nonempty ∧
        v = (∑ j ∈ S, x j) / ((S.card : ℝ) + (ℓ : ℝ))} ‖ApprovalCore.HarmonicEntropy.robinHood ℓ x‖ ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ ∑ j, ApprovalCore.HarmonicEntropy.posPart (x j - t) ≤ (ℓ : ℝ) * t}
        ‖ApprovalCore.HarmonicEntropy.robinHood ℓ x‖ := by
  open ApprovalCore.HarmonicEntropy in
  have hnn := hx.1
  rcases ℓ with _ | m
  · show IsGreatest _ ‖x‖ ∧ IsLeast _ ‖x‖
    have hxj : ∀ j, x j ≤ ‖x‖ := fun j =>
      (le_abs_self (x j)).trans ((Real.norm_eq_abs (x j)).symm ▸ norm_le_pi_norm x j)
    apply generic x 0 ‖x‖ (norm_nonneg _)
    · simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun j _ => max_eq_right (by linarith [hxj j])
    · by_contra h
      push Not at h
      have hd : Nonempty (Fin d) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have := hx.2
        simp at this
      obtain ⟨j0⟩ := hd
      have hpos : 0 < ‖x‖ := lt_of_le_of_lt (hnn j0) (h j0)
      have : ‖x‖ < ‖x‖ := (pi_norm_lt_iff hpos).mpr fun j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn j)]; exact h j
      exact lt_irrefl _ this
  · obtain ⟨a, ha, haeq⟩ := exists_root (m + 1) (by omega) x hx
    have hwa : waterLevel (m + 1) x = a := waterLevel_eq_of _ (by omega) x a ha haeq
    have hnorm : ‖robinHood (m + 1) x‖ = a := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg ha.1).mpr fun i => ?_
        refine Fin.addCases (fun j => ?_) (fun k => ?_) i
        · simp only [robinHood, hwa, Fin.append_left, Real.norm_eq_abs]
          rw [abs_of_nonneg (le_min (hnn j) ha.1)]; exact min_le_right _ _
        · simp only [robinHood, hwa, Fin.append_right, Real.norm_eq_abs, abs_of_nonneg ha.1,
            le_refl]
      · have := norm_le_pi_norm (robinHood (m + 1) x) (Fin.natAdd d (0 : Fin (m + 1)))
        simpa only [robinHood, hwa, Fin.append_right, Real.norm_eq_abs, abs_of_nonneg ha.1]
          using this
    rw [hnorm]
    apply generic x (m + 1) a ha.1 haeq.symm
    by_contra h
    push Not at h
    have h0 : ∑ j, ApprovalCore.HarmonicEntropy.posPart (x j - a) = 0 :=
      Finset.sum_eq_zero fun j _ => max_eq_right (by linarith [h j])
    rw [h0] at haeq
    have : a = 0 := by
      rcases mul_eq_zero.mp haeq with h1 | h1
      · push_cast at h1; linarith
      · exact h1
    have hd : Nonempty (Fin d) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hx.2
      simp at this
    obtain ⟨j0⟩ := hd
    linarith [h j0, hnn j0]
