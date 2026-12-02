-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_mjsq_as_jsq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:22.075163+00:00
-- url     : https://prove2.me/submissions/73763db4-4193-4358-a075-f23d287dd2c4

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.MjsqAsJsqD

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


/-- The number of kept events (arrivals and departures at positions above `n`) among `1, …, m`. -/
lemma kc_succ (M : ℕ → Mark) (n m : ℕ) :
    ((Finset.Icc 1 (m + 1)).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card =
      ((Finset.Icc 1 m).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card +
        if (M (m + 1)).arrival = true ∨ n < (M (m + 1)).pos then 1 else 0 := by
  have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.filter_insert]
  have hn : m + 1 ∉ (Finset.Icc 1 m).filter (fun s => (M s).arrival = true ∨ n < (M s).pos) := by
    simp
  split_ifs with hk
  · rw [Finset.card_insert_of_notMem hn]
  · rfl

/-- `orderedLen` is determined by its defining set. -/
lemma orderedLen_congr (N N' : ℕ) (Q Q' : ℕ → ℕ) (c c' : ℕ)
    (h : ∀ i, N + 1 ≤ Q i + c ↔ N' + 1 ≤ Q' i + c') :
    orderedLen N Q c = orderedLen N' Q' c' := by
  unfold orderedLen
  congr 1
  ext i
  exact h i

lemma orderedLen_eq_zero (N : ℕ) (Q : ℕ → ℕ) (c : ℕ) (h : ∀ i, 1 ≤ i → ¬ N + 1 ≤ Q i + c) :
    orderedLen N Q c = 0 := by
  unfold orderedLen
  refine le_antisymm (csSup_le' fun i hi => ?_) (Nat.zero_le _)
  by_contra h0
  exact h i (by omega) hi

/-- **MJSQ(n) with `N` servers is JSQ with `N − n` servers** (one step). -/
lemma step_relabel (b : ℕ∞) (N n : ℕ) (hn : n < N) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (h1 : Q 1 ≤ N - n) (m m' : Mark) (hm : m.arrival = false → 1 ≤ m.pos ∧ m.pos ≤ N) :
    (((m.arrival = true ∨ n < m.pos) →
      (m'.arrival = m.arrival ∧ (m.arrival = false → m'.pos + n = m.pos)) →
      Function.update (stepRule b N (mjsqPosition n) Q m) 0 (N - n) =
        stepRule b (N - n) jsqPosition (Function.update Q 0 (N - n)) m') ∧
    (¬ (m.arrival = true ∨ n < m.pos) → stepRule b N (mjsqPosition n) Q m = Q)) ∧
    stepRule b N (mjsqPosition n) Q m 1 ≤ N - n := by
  have hQ0 : Q 0 = N := hQ.1
  have hanti : Antitone Q := hQ.2.1
  have hupd : ∀ i, 1 ≤ i → Function.update Q 0 (N - n) i = Q i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hupd0 : Function.update Q 0 (N - n) 0 = N - n := Function.update_self _ _ _
  by_cases ha : m.arrival = true
  · -- arrival
    have hI : orderedLen N Q (n + 1) = orderedLen (N - n) (Function.update Q 0 (N - n)) 1 := by
      refine orderedLen_congr _ _ _ _ _ _ fun i => ?_
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; rw [hQ0, hupd0]; omega
      · rw [hupd i h]; omega
    set I := orderedLen N Q (n + 1) with hIdef
    have hl := le_orderedLen_iff N b Q hQ (n + 1) (by omega) (by omega)
    have e1 : stepRule b N (mjsqPosition n) Q m = arrive b N Q (n + 1) := by
      simp only [stepRule, ha, if_true]; rfl
    refine ⟨⟨fun _ hm' => ?_, fun hk => absurd (Or.inl ha) hk⟩, ?_⟩
    · have e2 : stepRule b (N - n) jsqPosition (Function.update Q 0 (N - n)) m' =
          arrive b (N - n) (Function.update Q 0 (N - n)) 1 := by
        simp only [stepRule, hm'.1, ha, if_true]; rfl
      rw [e1, e2]
      unfold arrive
      rw [← hI]
      split_ifs with hb
      · rw [Function.update_comm (by omega : I + 1 ≠ 0), hupd (I + 1) (by omega)]
      · rfl
    · rw [e1]
      unfold arrive
      split_ifs with hb
      · by_cases hI0 : orderedLen N Q (n + 1) = 0
        · rw [hI0, zero_add, Function.update_self]
          have : ¬ N + 1 ≤ Q 1 + (n + 1) := fun h => by have := (hl 1).mpr h; omega
          omega
        · rw [Function.update_of_ne (by omega)]; exact h1
      · exact h1
  · -- departure
    have hd : m.arrival = false := by simpa using ha
    obtain ⟨hk1, hkN⟩ := hm hd
    by_cases hk : n < m.pos
    · refine ⟨⟨fun _ hm' => ?_, fun hk' => absurd (Or.inr hk) hk'⟩, ?_⟩
      · have hp := hm'.2 hd
        have hI : orderedLen N Q m.pos = orderedLen (N - n) (Function.update Q 0 (N - n)) m'.pos := by
          refine orderedLen_congr _ _ _ _ _ _ fun i => ?_
          rcases Nat.eq_zero_or_pos i with h | h
          · subst h; rw [hQ0, hupd0]; omega
          · rw [hupd i h]; omega
        have e1 : stepRule b N (mjsqPosition n) Q m = depart N Q m.pos := by
          simp only [stepRule, hd, Bool.false_eq_true, if_false]
        have e2 : stepRule b (N - n) jsqPosition (Function.update Q 0 (N - n)) m' =
            depart (N - n) (Function.update Q 0 (N - n)) m'.pos := by
          simp only [stepRule, hm'.1, hd, Bool.false_eq_true, if_false]
        rw [e1, e2]
        unfold depart
        rw [← hI]
        split_ifs with hb
        · rw [Function.update_comm (by omega : orderedLen N Q m.pos ≠ 0),
            hupd _ (by omega)]
        · rfl
      · have e1 : stepRule b N (mjsqPosition n) Q m = depart N Q m.pos := by
          simp only [stepRule, hd, Bool.false_eq_true, if_false]
        rw [e1]
        unfold depart
        split_ifs with hb
        · by_cases hI1 : orderedLen N Q m.pos = 1
          · rw [hI1, Function.update_self]; omega
          · rw [Function.update_of_ne (Ne.symm hI1)]; exact h1
        · exact h1
    · have hzero : orderedLen N Q m.pos = 0 := orderedLen_eq_zero _ _ _ fun i hi h => by
        have := hanti hi
        omega
      have hnop : stepRule b N (mjsqPosition n) Q m = Q := by
        simp only [stepRule, hd, Bool.false_eq_true, if_false, depart, hzero]
        simp
      refine ⟨⟨fun hk' => absurd hk' (by simp [hd, hk]), fun _ => hnop⟩, ?_⟩
      rw [hnop]; exact h1

theorem mjsq_as_jsq (b : ℕ∞) (N n : ℕ) (hn : n < N) (Q₀ : ℕ → ℕ)
    (hQ₀ : IsOccupancy N b Q₀) (h1 : Q₀ 1 ≤ N - n) (M M' : ℕ → Mark)
    (hM : ∀ r, 1 ≤ r → (M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)
    (hM' : ∀ r, 1 ≤ r → ((M r).arrival = true ∨ n < (M r).pos) →
      (M' ((Finset.Icc 1 r).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).arrival =
        (M r).arrival ∧
      ((M r).arrival = false →
        (M' ((Finset.Icc 1 r).filter
          (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).pos + n = (M r).pos))
    (m : ℕ) :
    Function.update (stateAfterRule b N (mjsqPosition n) Q₀ M m) 0 (N - n) =
      stateAfterRule b (N - n) jsqPosition (Function.update Q₀ 0 (N - n)) M'
        ((Finset.Icc 1 m).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card ∧
    stateAfterRule b N (mjsqPosition n) Q₀ M m 1 ≤ N - n := by
  have hocc : ∀ j, IsOccupancy N b (stateAfterRule b N (mjsqPosition n) Q₀ M j) := fun j =>
    occ_state b N (mjsqPosition n) Q₀ hQ₀ M j (fun r hr _ =>
      ⟨fun _ => ⟨by simp [mjsqPosition], by simp [mjsqPosition]; omega⟩, hM r hr⟩) j le_rfl
  induction m with
  | zero => simp [stateAfterRule, h1]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := step_relabel b N n hn _ (hocc m) ih2 (M (m + 1))
      (M' ((Finset.Icc 1 (m + 1)).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card)
      (hM (m + 1) (by omega))
    refine ⟨?_, hs.2⟩
    rw [kc_succ]
    split_ifs with hk
    · rw [show stateAfterRule b N (mjsqPosition n) Q₀ M (m + 1) =
          stepRule b N (mjsqPosition n) (stateAfterRule b N (mjsqPosition n) Q₀ M m) (M (m + 1))
          from rfl, hs.1.1 hk (hM' (m + 1) (by omega) hk), ih1, kc_succ, if_pos hk]
      rfl
    · rw [show stateAfterRule b N (mjsqPosition n) Q₀ M (m + 1) =
          stepRule b N (mjsqPosition n) (stateAfterRule b N (mjsqPosition n) Q₀ M m) (M (m + 1))
          from rfl, hs.1.2 hk, add_zero]
      exact ih1

end PowerOfDUniversality.Diffusion.MjsqAsJsqD

open PowerOfDUniversality.Diffusion in
theorem solution (b : ℕ∞) (N n : ℕ) (hn : n < N) (Q₀ : ℕ → ℕ)
    (hQ₀ : IsOccupancy N b Q₀) (h1 : Q₀ 1 ≤ N - n) (M M' : ℕ → Mark)
    (hM : ∀ r, 1 ≤ r → (M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)
    (hM' : ∀ r, 1 ≤ r → ((M r).arrival = true ∨ n < (M r).pos) →
      (M' ((Finset.Icc 1 r).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).arrival =
        (M r).arrival ∧
      ((M r).arrival = false →
        (M' ((Finset.Icc 1 r).filter
          (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).pos + n = (M r).pos))
    (m : ℕ) :
    Function.update (stateAfterRule b N (mjsqPosition n) Q₀ M m) 0 (N - n) =
      stateAfterRule b (N - n) jsqPosition (Function.update Q₀ 0 (N - n)) M'
        ((Finset.Icc 1 m).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card ∧
    stateAfterRule b N (mjsqPosition n) Q₀ M m 1 ≤ N - n :=
  PowerOfDUniversality.Diffusion.MjsqAsJsqD.mjsq_as_jsq b N n hn Q₀ hQ₀ h1 M M' hM hM' m
