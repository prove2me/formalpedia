-- Prove2me | solution 1 for ApprovalCore.HarmonicEntropy.section_5_1_uniformity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:34:03.384132+00:00
-- url     : https://prove2.me/submissions/31bc9a50-1c3d-4a3b-a6c1-c8c0de3b6896

import Mathlib
import Definitions.hex_59.hex_2b.Def_ApprovalCore_HarmonicEntropy_RobinHood

namespace ApprovalCore.HarmonicEntropy.Uniform51Aux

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

lemma main {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ stdSimplex ℝ (Fin d)) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) : robinHood (ℓ + 1) x = Phi (robinHood ℓ x) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨a, ha, haeq⟩ := exists_root (m + 1) (by omega) x hx
  obtain ⟨b, hb, hbeq⟩ := exists_root (m + 1 + 1) (by omega) x hx
  have hwa : waterLevel (m + 1) x = a := waterLevel_eq_of _ (by omega) x a ha haeq
  have hwb : waterLevel (m + 1 + 1) x = b := waterLevel_eq_of _ (by omega) x b hb hbeq
  have hba : b ≤ a := by
    by_contra h
    push Not at h
    have hle : ∑ j, posPart (x j - b) ≤ ∑ j, posPart (x j - a) :=
      Finset.sum_le_sum fun j _ => max_le_max (by linarith) le_rfl
    push_cast at haeq hbeq
    nlinarith [hb.1]
  have hy : waterLevel 1 (robinHood (m + 1) x) = b := by
    apply waterLevel_eq_of 1 le_rfl _ b hb
    simp only [robinHood, hwa, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
    have hkey : ∀ j, posPart (min (x j) a - b) = posPart (x j - b) - posPart (x j - a) := by
      intro j; unfold posPart
      rcases le_total (x j) a with h | h
      · rw [min_eq_left h, max_eq_right (by linarith : x j - a ≤ 0)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ a - b),
          max_eq_left (by linarith : (0:ℝ) ≤ x j - b), max_eq_left (by linarith : (0:ℝ) ≤ x j - a)]
        ring
    rw [Finset.sum_congr rfl fun j _ => hkey j, Finset.sum_sub_distrib,
      show posPart (a - b) = a - b from max_eq_left (by linarith)]
    push_cast at haeq hbeq ⊢
    linarith
  funext i
  have hy' : waterLevel (0 + 1)
      (Fin.append (fun j => min (x j) a) fun _ : Fin (m + 1) => a) = b := by
    rw [← hy]; simp only [robinHood, hwa]
  simp only [Phi, robinHood, hwa, hwb, hy']
  rcases i with ⟨i, hi⟩
  simp only [Fin.append, Fin.addCases]
  by_cases h1 : i < d
  · have h2 : i < d + (m + 1) := by omega
    simp [h1, h2, Fin.castLT, min_assoc, min_eq_right hba]
  · by_cases h2 : i < d + (m + 1)
    · simp [h1, h2, Fin.castLT, min_eq_right hba]
    · simp [h1, h2]

lemma phiIter_eq {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ stdSimplex ℝ (Fin d)) :
    ∀ m : ℕ, phiIter (m + 1) x = robinHood (m + 1) x
  | 0 => rfl
  | m + 1 => by
    show Phi (phiIter (m + 1) x) = _
    rw [phiIter_eq x hx m, main x hx (m + 1) (by omega)]

lemma uniform {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ stdSimplex ℝ (Fin d))
    (hpos : StrictlyPositive x) (M : ℕ) (hM : ∀ j, 1 / x j < (M : ℝ)) :
    IsUniform (phiIter M x) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := hx.2; simp at this
    · exact h
  have hM0 : 0 < M := by
    have h := hM ⟨0, hd⟩
    have : (0 : ℝ) < 1 / x ⟨0, hd⟩ := by have := hpos ⟨0, hd⟩; positivity
    exact_mod_cast this.trans h
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [phiIter_eq x hx m]
  set t : ℝ := 1 / ((d : ℝ) + (m + 1 : ℕ)) with ht
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) + (m + 1 : ℕ) := by positivity
  have hxt : ∀ j, t ≤ x j := by
    intro j
    have h1 := hM j
    have hxj := hpos j
    rw [div_lt_iff₀ hxj] at h1
    rw [ht, div_le_iff₀ hden]
    push_cast at h1 ⊢
    nlinarith
  have htw : waterLevel (m + 1) x = t := by
    apply waterLevel_eq_of _ (by omega) x t
    · refine ⟨by positivity, ?_⟩
      rw [ht, div_le_one hden]
      push_cast
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    · have hs : ∑ j, posPart (x j - t) = ∑ j, (x j - t) :=
        Finset.sum_congr rfl fun j _ => max_eq_left (by linarith [hxt j])
      rw [hs, Finset.sum_sub_distrib, hx.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [ht]
      field_simp
      ring
  intro i
  have hgoal : (1 : ℝ) / ((d + (m + 1) : ℕ) : ℝ) = t := by rw [ht]; push_cast; ring
  rw [hgoal]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [robinHood, htw, Fin.append_left]; exact min_eq_right (hxt j)
  · simp only [robinHood, htw, Fin.append_right]

end ApprovalCore.HarmonicEntropy.Uniform51Aux

theorem solution {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ stdSimplex ℝ (Fin d))
    (hpos : ApprovalCore.HarmonicEntropy.StrictlyPositive x) (M : ℕ) (hM : ∀ j, 1 / x j < (M : ℝ)) :
    ApprovalCore.HarmonicEntropy.IsUniform (ApprovalCore.HarmonicEntropy.phiIter M x) :=
  ApprovalCore.HarmonicEntropy.Uniform51Aux.uniform x hx hpos M hM
