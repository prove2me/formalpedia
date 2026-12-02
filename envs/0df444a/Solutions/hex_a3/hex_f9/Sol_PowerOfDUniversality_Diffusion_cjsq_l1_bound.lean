-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.cjsq_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:02:14.024624+00:00
-- url     : https://prove2.me/submissions/a72f6307-ecec-4a43-8e0c-b8222dbc7daf

import Mathlib
import Theorems.hex_79.hex_57.Thm_PowerOfDUniversality_Diffusion_proposition_3_1_rule

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.L1BoundD

open PowerOfDUniversality.Diffusion

lemma le_orderedLen_iff (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) (i : ℕ) :
    i ≤ orderedLen N Q c ↔ N + 1 ≤ Q i + c := by
  obtain ⟨h0, hanti, _, M, hM⟩ := hQ
  have hbdd : BddAbove {i : ℕ | N + 1 ≤ Q i + c} := by
    refine ⟨M, fun j hj => ?_⟩
    by_contra h
    push Not at h
    have := hM j h.le
    simp only [Set.mem_ofPred_eq] at hj
    omega
  have hne : ({i : ℕ | N + 1 ≤ Q i + c}).Nonempty := ⟨0, by simp [h0]; omega⟩
  constructor
  · intro hi
    have hmem := Nat.sSup_mem hne hbdd
    have := hanti hi
    simp only [Set.mem_ofPred_eq] at hmem
    unfold orderedLen at this
    omega
  · intro hi
    exact le_csSup hbdd hi

lemma orderedLen_le_b (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : ((orderedLen N Q c : ℕ) : ℕ∞) ≤ b := by
  by_contra h
  push Not at h
  have h1 := (le_orderedLen_iff N b Q hQ c hc1 hcN (orderedLen N Q c)).mp le_rfl
  have h2 := hQ.2.2.1 _ h
  omega

lemma arrive_apply (b : ℕ∞) (N : ℕ) (Q : ℕ → ℕ) (c : ℕ) (i : ℕ) :
    arrive b N Q c i = Q i +
      (if ((orderedLen N Q c : ℕ) : ℕ∞) < b ∧ i = orderedLen N Q c + 1 then 1 else 0) := by
  unfold arrive
  by_cases h : ((orderedLen N Q c : ℕ) : ℕ∞) < b
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q c + 1
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma depart_apply (N : ℕ) (Q : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    depart N Q k i = Q i -
      (if 1 ≤ orderedLen N Q k ∧ i = orderedLen N Q k then 1 else 0) := by
  unfold depart
  by_cases h : 1 ≤ orderedLen N Q k
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q k
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma occ_arrive (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : IsOccupancy N b (arrive b N Q c) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q c = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ c hc1 hcN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + c := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arrive_apply, hI, h0]; simp
  · intro i j hij
    show arrive b N Q c j ≤ arrive b N Q c i
    rw [arrive_apply, arrive_apply, hI]
    have := hanti hij
    by_cases hj : j = I + 1
    · subst hj
      by_cases hi : i = I + 1
      · subst hi; exact le_rfl
      · have : Q I ≤ Q i := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [arrive_apply, hI, hzero i hi]
    rw [if_neg]
    rintro ⟨h1, rfl⟩
    have : ((I : ℕ∞) + 1) ≤ b := Order.add_one_le_of_lt h1
    push_cast at hi
    exact absurd (lt_of_le_of_lt this hi) (lt_irrefl _)
  · refine ⟨M + I + 2, fun i hi => ?_⟩
    rw [arrive_apply, hI, hM i (by omega)]
    rw [if_neg (fun e => by omega)]

lemma occ_depart (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : IsOccupancy N b (depart N Q k) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q k = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ k hk1 hkN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + k := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [depart_apply, hI, h0]; split_ifs <;> omega
  · intro i j hij
    show depart N Q k j ≤ depart N Q k i
    rw [depart_apply, depart_apply, hI]
    have := hanti hij
    by_cases hi : i = I
    · subst hi
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · have : Q j ≤ Q (i + 1) := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [depart_apply, hzero i hi]
    simp
  · exact ⟨M, fun i hi => by rw [depart_apply, hM i hi]; simp⟩


lemma occ_state (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ) (hQ : IsOccupancy N b Q₀)
    (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ pos (M r) ∧ pos (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)) :
    ∀ j, j ≤ n → IsOccupancy N b (stateAfterRule b N pos Q₀ M j) := by
  intro j
  induction j with
  | zero => intro _; exact hQ
  | succ j ih =>
    intro hj
    have ox := ih (by omega)
    obtain ⟨ha, hd⟩ := hM (j + 1) (by omega) hj
    show IsOccupancy N b (stepRule b N pos (stateAfterRule b N pos Q₀ M j) (M (j + 1)))
    unfold stepRule
    by_cases h : (M (j + 1)).arrival = true
    · rw [if_pos h]; exact occ_arrive N b _ ox _ (ha h).1 (ha h).2
    · rw [if_neg h]
      have h' : (M (j + 1)).arrival = false := by simpa using h
      exact occ_depart N b _ ox _ (hd h').1 (hd h').2

/-- The integer core of the bound. -/
lemma core (X Y Z : ℕ → ℤ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (lJ lC lM : ℤ)
    (hlJ : 0 ≤ lJ) (hlC : 0 ≤ lC) (K k : ℕ) (hkK : k + 1 ≤ K)
    (hJM : ∀ m, 1 ≤ m → ∑ i ∈ Finset.Ico m K, Y i + lJ ≤ ∑ i ∈ Finset.Ico m K, Z i + lM)
    (hJC : ∀ m, 1 ≤ m → ∑ i ∈ Finset.Ico m K, Y i + lJ ≤ ∑ i ∈ Finset.Ico m K, X i + lC)
    (hCM : ∀ m, 1 ≤ m → ∑ i ∈ Finset.Ico m K, X i + lC ≤ ∑ i ∈ Finset.Ico m K, Z i + lM) :
    ∑ i ∈ Finset.Ico 1 K, |X i - Y i| ≤
      (2 * k + 1) * (∑ i ∈ Finset.Ico 1 K, |Z i - Y i| + lM) +
        2 * ∑ i ∈ Finset.Ico (k + 1) K, Y i := by
  set S := ∑ i ∈ Finset.Ico 1 K, |Z i - Y i| with hS
  have split : ∀ (W : ℕ → ℤ) m, m < K →
      ∑ i ∈ Finset.Ico m K, W i = W m + ∑ i ∈ Finset.Ico (m + 1) K, W i :=
    fun W m hm => Finset.sum_eq_sum_Ico_succ_bot hm W
  have hD : ∀ j, 1 ≤ j →
      ∑ i ∈ Finset.Ico j K, Z i - ∑ i ∈ Finset.Ico j K, Y i ≤ S := by
    intro j hj
    rw [← Finset.sum_sub_distrib]
    calc ∑ i ∈ Finset.Ico j K, (Z i - Y i) ≤ ∑ i ∈ Finset.Ico j K, |Z i - Y i| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico hj le_rfl) (fun i _ _ => abs_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  -- per-level bound
  have hterm : ∀ m ∈ Finset.Ico 1 (k + 1), |X m - Y m| ≤ 2 * (S + lM) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hmK : m < K := by omega
    have a1 := hCM m hm.1
    have a2 := hJC (m + 1) (by omega)
    have a3 := hJC m hm.1
    have a4 := hCM (m + 1) (by omega)
    have d1 := hD m hm.1
    have d2 := hD (m + 1) (by omega)
    rw [split X m hmK, split Z m hmK] at a1
    rw [split Y m hmK] at a3
    rw [split X m hmK] at a3
    rw [abs_le]
    have e1 := split Y m hmK
    have e2 := split Z m hmK
    constructor <;> linarith
  have hfirst : ∑ i ∈ Finset.Ico 1 (k + 1), |X i - Y i| ≤ k * (2 * (S + lM)) := by
    calc ∑ i ∈ Finset.Ico 1 (k + 1), |X i - Y i| ≤ ∑ i ∈ Finset.Ico 1 (k + 1), 2 * (S + lM) :=
          Finset.sum_le_sum hterm
      _ = k * (2 * (S + lM)) := by simp
  have hsecond : ∑ i ∈ Finset.Ico (k + 1) K, |X i - Y i| ≤
      ∑ i ∈ Finset.Ico (k + 1) K, X i + ∑ i ∈ Finset.Ico (k + 1) K, Y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_le]; constructor <;> linarith [hX i, hY i]
  have hC := hCM (k + 1) (by omega)
  have hd := hD (k + 1) (by omega)
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ k + 1 by omega) hkK]
  have hlM : 0 ≤ lM := by
    have := hJM K (by omega)
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at this
    linarith
  nlinarith

lemma dS_sub (N : ℕ) (x y : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    diffScaled N x i - diffScaled N y i = ((x i : ℝ) - y i) / Real.sqrt N := by
  unfold diffScaled
  have h0 : i ≠ 0 := by omega
  by_cases h1 : i = 1
  · subst h1; simp only [one_ne_zero, if_false, if_true]; ring
  · simp only [h0, h1, if_false]; ring

lemma l1_scaled (N K : ℕ) (x y : ℕ → ℕ) (_hx0 : x 0 = y 0)
    (hK : ∀ i, K ≤ i → x i = 0 ∧ y i = 0) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N x) (diffScaled N y) =
      ENNReal.ofReal ((∑ i ∈ Finset.Ico 1 K, |(x i : ℝ) - y i|) / Real.sqrt N) := by
  unfold PowerOfDUniversality.Fluid.l1dist
  rw [tsum_eq_sum (s := Finset.Ico 1 K)]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dS_sub N x y i (Finset.mem_Ico.mp hi).1, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro i hi
    rw [Finset.mem_Ico, not_and_or] at hi
    by_cases h0 : i = 0
    · subst h0; simp [diffScaled]
    · have hiK : K ≤ i := by omega
      rw [dS_sub N x y i (by omega), (hK i hiK).1, (hK i hiK).2]
      simp

lemma l1_trunc (N K k : ℕ) (hk : 1 ≤ k) (y : ℕ → ℕ) (hK : ∀ i, K ≤ i → y i = 0) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N y)
        (fun i => if i ≤ k then diffScaled N y i else 0) =
      ENNReal.ofReal ((∑ i ∈ Finset.Ico (k + 1) K, (y i : ℝ)) / Real.sqrt N) := by
  unfold PowerOfDUniversality.Fluid.l1dist
  have hval : ∀ i, k + 1 ≤ i → diffScaled N y i = (y i : ℝ) / Real.sqrt N := by
    intro i hi
    unfold diffScaled
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [h0, h1]
  rw [tsum_eq_sum (s := Finset.Ico (k + 1) K)]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).1
    dsimp only
    rw [if_neg (by omega), sub_zero, hval i hi', abs_of_nonneg (by positivity)]
  · intro i hi
    rw [Finset.mem_Ico, not_and_or] at hi
    dsimp only
    by_cases hik : i ≤ k
    · simp [hik]
    · rw [if_neg hik, sub_zero, hval i (by omega)]
      rcases hi with hi | hi
      · omega
      · push Not at hi; simp [hK i hi]

theorem l1bound (b : ℕ∞) (N : ℕ) (posJ posC posM : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (hQ : IsOccupancy N b Q₀) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ posC (M r) ∧
        posC (M r) ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (k : ℕ) (hk : 1 ≤ k) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posC Q₀ M n))
        (diffScaled N (stateAfterRule b N posJ Q₀ M n)) ≤
      ((2 * k + 1 : ℕ) : ℝ≥0∞) *
          (PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posM Q₀ M n))
              (diffScaled N (stateAfterRule b N posJ Q₀ M n)) +
            ENNReal.ofReal ((lossAfterRule b N posM Q₀ M n : ℝ) / Real.sqrt N)) +
        2 * PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posJ Q₀ M n))
          (fun i => if i ≤ k then diffScaled N (stateAfterRule b N posJ Q₀ M n) i else 0) := by
  set x := stateAfterRule b N posC Q₀ M n
  set y := stateAfterRule b N posJ Q₀ M n
  set z := stateAfterRule b N posM Q₀ M n
  have hMJ : ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N) := fun r h1 h2 =>
    ⟨fun ha => by obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨a, by omega⟩, (hM r h1 h2).2⟩
  have hMC : ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ posC (M r) ∧ posC (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N) := fun r h1 h2 =>
    ⟨fun ha => by obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨by omega, by omega⟩,
      (hM r h1 h2).2⟩
  have hMM : ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N) := fun r h1 h2 =>
    ⟨fun ha => by obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨by omega, d⟩, (hM r h1 h2).2⟩
  have ox := occ_state b N posC Q₀ hQ M n hMC n le_rfl
  have oy := occ_state b N posJ Q₀ hQ M n hMJ n le_rfl
  have oz := occ_state b N posM Q₀ hQ M n hMM n le_rfl
  obtain ⟨Vx, hVx⟩ := ox.2.2.2
  obtain ⟨Vy, hVy⟩ := oy.2.2.2
  obtain ⟨Vz, hVz⟩ := oz.2.2.2
  set K := max (max Vx Vy) (max Vz (k + 1))
  have hKx : ∀ i, K ≤ i → x i = 0 := fun i hi => hVx i (by omega)
  have hKy : ∀ i, K ≤ i → y i = 0 := fun i hi => hVy i (by omega)
  have hKz : ∀ i, K ≤ i → z i = 0 := fun i hi => hVz i (by omega)
  have hkK : k + 1 ≤ K := by omega
  have h0 : ∀ m K', 1 ≤ m → (∀ i, K' ≤ i → Q₀ i = 0 ∧ Q₀ i = 0) →
      ∑ i ∈ Finset.Ico m K', Q₀ i ≤ ∑ i ∈ Finset.Ico m K', Q₀ i := fun _ _ _ _ => le_rfl
  have pJM := fun m hm => proposition_3_1_rule b N posJ posM Q₀ Q₀ hQ hQ M n
    (fun r h1 h2 => ⟨fun ha => by
      obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨a, by omega, d⟩, (hM r h1 h2).2⟩)
    h0 m K hm (fun i hi => ⟨hKy i hi, hKz i hi⟩)
  have pJC := fun m hm => proposition_3_1_rule b N posJ posC Q₀ Q₀ hQ hQ M n
    (fun r h1 h2 => ⟨fun ha => by
      obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨a, b', by omega⟩, (hM r h1 h2).2⟩)
    h0 m K hm (fun i hi => ⟨hKy i hi, hKx i hi⟩)
  have pCM := fun m hm => proposition_3_1_rule b N posC posM Q₀ Q₀ hQ hQ M n
    (fun r h1 h2 => ⟨fun ha => by
      obtain ⟨a, b', c, d⟩ := (hM r h1 h2).1 ha; exact ⟨by omega, c, d⟩, (hM r h1 h2).2⟩)
    h0 m K hm (fun i hi => ⟨hKx i hi, hKz i hi⟩)
  have hcore := core (fun i => (x i : ℤ)) (fun i => (y i : ℤ)) (fun i => (z i : ℤ))
    (fun i => by positivity) (fun i => by positivity)
    (lossAfterRule b N posJ Q₀ M n) (lossAfterRule b N posC Q₀ M n)
    (lossAfterRule b N posM Q₀ M n) (by positivity) (by positivity) K k hkK
    (fun m hm => by have := pJM m hm; exact_mod_cast this)
    (fun m hm => by have := pJC m hm; exact_mod_cast this)
    (fun m hm => by have := pCM m hm; exact_mod_cast this)
  -- move to the reals
  have hcoreR : ∑ i ∈ Finset.Ico 1 K, |(x i : ℝ) - y i| ≤
      (2 * k + 1) * (∑ i ∈ Finset.Ico 1 K, |(z i : ℝ) - y i| +
        (lossAfterRule b N posM Q₀ M n : ℝ)) + 2 * ∑ i ∈ Finset.Ico (k + 1) K, (y i : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hcore
    push_cast at this
    exact this
  have hx0 : x 0 = y 0 := ox.1.trans oy.1.symm
  have hz0 : z 0 = y 0 := oz.1.trans oy.1.symm
  rw [l1_scaled N K x y hx0 (fun i hi => ⟨hKx i hi, hKy i hi⟩),
    l1_scaled N K z y hz0 (fun i hi => ⟨hKz i hi, hKy i hi⟩), l1_trunc N K k hk y hKy]
  set A := ∑ i ∈ Finset.Ico 1 K, |(z i : ℝ) - y i|
  set B := ∑ i ∈ Finset.Ico (k + 1) K, (y i : ℝ)
  set C := ∑ i ∈ Finset.Ico 1 K, |(x i : ℝ) - y i|
  set L := (lossAfterRule b N posM Q₀ M n : ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hL : 0 ≤ L := by positivity
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have e : ((2 * k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (A / Real.sqrt N) +
      ENNReal.ofReal (L / Real.sqrt N)) + 2 * ENNReal.ofReal (B / Real.sqrt N) =
      ENNReal.ofReal (((2 * k + 1) * (A + L) + 2 * B) / Real.sqrt N) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [e]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right hcoreR hs

end PowerOfDUniversality.Diffusion.L1BoundD

open PowerOfDUniversality.Diffusion in
theorem solution (b : ℕ∞) (N : ℕ) (posJ posC posM : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (hQ : IsOccupancy N b Q₀) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ posC (M r) ∧
        posC (M r) ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (k : ℕ) (hk : 1 ≤ k) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posC Q₀ M n))
        (diffScaled N (stateAfterRule b N posJ Q₀ M n)) ≤
      ((2 * k + 1 : ℕ) : ℝ≥0∞) *
          (PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posM Q₀ M n))
              (diffScaled N (stateAfterRule b N posJ Q₀ M n)) +
            ENNReal.ofReal ((lossAfterRule b N posM Q₀ M n : ℝ) / Real.sqrt N)) +
        2 * PowerOfDUniversality.Fluid.l1dist (diffScaled N (stateAfterRule b N posJ Q₀ M n))
          (fun i => if i ≤ k then diffScaled N (stateAfterRule b N posJ Q₀ M n) i else 0) :=
  PowerOfDUniversality.Diffusion.L1BoundD.l1bound b N posJ posC posM Q₀ hQ M n hM k hk
