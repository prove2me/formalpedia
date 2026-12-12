-- Prove2me | solution 1 for WitnessIsolation.AffineCollapse.flag_singleton_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:32:50.211731+00:00
-- url     : https://prove2.me/submissions/f0232e48-4d2f-448a-8105-c792459269d1

import Definitions.hex_0a.hex_fe.Def_WitnessIsolation_AffineCollapse_regions

set_option autoImplicit false
noncomputable section
open scoped Classical

open WitnessIsolation.AffineCollapse

private def snocWord {t : ℕ} (b : Bool) : Bits t ↪ Bits (t+1) where
  toFun u := Fin.snoc u b
  inj' := fun _ _ h => (Fin.snoc_injective2 h).1

private def slice {t : ℕ} (T : Finset (Bits (t+1))) (b : Bool) : Finset (Bits t) :=
  Finset.univ.filter (fun u => Fin.snoc u b ∈ T)

private lemma mem_slice {t : ℕ} {T : Finset (Bits (t+1))} {b : Bool} {u : Bits t} :
    u ∈ slice T b ↔ Fin.snoc u b ∈ T := by simp [slice]

private lemma map_slice {t : ℕ} (T : Finset (Bits (t+1))) (b : Bool) :
    (slice T b).map (snocWord b) = T.filter (fun u => u (Fin.last t) = b) := by
  ext x
  simp only [Finset.mem_map, mem_slice, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hu, ?_⟩
    change @Fin.snoc t (fun _ => Bool) u b (Fin.last t) = b
    simp
  · rintro ⟨hx, hb⟩
    refine ⟨Fin.init x, ?_, ?_⟩
    · rwa [← hb, Fin.snoc_init_self]
    · change Fin.snoc (Fin.init x) b = x
      rw [← hb, Fin.snoc_init_self]

private lemma card_slice_sum {t : ℕ} (T : Finset (Bits (t+1))) :
    (slice T false).card + (slice T true).card = T.card := by
  rw [← Finset.card_map (f := snocWord false), map_slice,
    ← Finset.card_map (f := snocWord true) (s := slice T true), map_slice]
  have h : (fun u : Bits (t+1) => u (Fin.last t) = true) =
      (fun u => ¬ u (Fin.last t) = false) := by
    funext u
    apply propext
    cases u (Fin.last t) <;> simp
  simp only [h, Finset.card_filter_add_card_filter_not]

private lemma slice_inter_flag {t j : ℕ} (_hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b : Bool) :
    slice (T ∩ flag (Fin.snoc z b) j) b = slice T b ∩ flag z j := by
  ext u
  simp only [mem_slice, Finset.mem_inter, flag, Finset.mem_filter_univ]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    simpa using h i.castSucc hi
  · intro h i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro _
      simp
    · intro ha
      simpa using h a ha

private lemma inter_flag_last {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b b' : Bool) (hne : b ≠ b') :
    slice (T ∩ flag (Fin.snoc z b) j) b' = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h := (Finset.mem_filter.mp (Finset.mem_inter.mp (mem_slice.mp hu)).2).2 (Fin.last t)
    (by simpa using hj)
  exact hne (by simpa using h.symm)

private lemma card_inter_flag {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b : Bool) :
    (T ∩ flag (Fin.snoc z b) j).card = (slice T b ∩ flag z j).card := by
  have h := card_slice_sum (T ∩ flag (Fin.snoc z b) j)
  cases b with
  | false =>
      simpa [slice_inter_flag hj, inter_flag_last hj T z false true (by decide)] using h.symm
  | true =>
      simpa [slice_inter_flag hj, inter_flag_last hj T z true false (by decide)] using h.symm

private def flagCount {t : ℕ} (T : Finset (Bits t)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : Bits t => (T ∩ flag z j).card = 1)).card

private lemma flagCount_step {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1))) :
    flagCount T j = flagCount (slice T false) j + flagCount (slice T true) j := by
  let good : Finset (Bits (t+1)) := Finset.univ.filter (fun z => (T ∩ flag z j).card = 1)
  have hs (b : Bool) : (slice good b).card = flagCount (slice T b) j := by
    congr 1
    ext z
    simp [good, mem_slice, card_inter_flag hj]
  rw [← hs false, ← hs true]
  exact (card_slice_sum good).symm

private lemma flagCount_top {t : ℕ} (T : Finset (Bits t)) :
    flagCount T t = if T.card = 1 then 2^t else 0 := by
  have hflag (z : Bits t) : flag z t = Finset.univ := by
    ext x
    simp only [flag, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    intro i hi
    exact (Nat.not_le_of_lt i.isLt hi).elim
  simp only [flagCount, hflag, Finset.inter_univ]
  split
  · simp [*]
  · simp [*]

private def flagSum {t : ℕ} (T : Finset (Bits t)) : ℕ :=
  ∑ j ∈ Finset.range (t+1), flagCount T j

private lemma flagSum_empty (t : ℕ) : flagSum (∅ : Finset (Bits t)) = 0 := by
  simp [flagSum, flagCount]

private lemma flagSum_step {t : ℕ} (T : Finset (Bits (t+1))) :
    flagSum T = flagSum (slice T false) + flagSum (slice T true) +
      (if T.card = 1 then 2^(t+1) else 0) := by
  unfold flagSum
  rw [Finset.sum_range_succ, flagCount_top, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact flagCount_step (by simpa using hj) T

private lemma flagSum_lt {t : ℕ} (T : Finset (Bits t)) : flagSum T < 2^(t+1) := by
  induction t with
  | zero =>
      simp [flagSum, flagCount_top]
      split <;> decide
  | succ t ih =>
      rw [flagSum_step, pow_succ 2 (t+1)]
      have h₀ := ih (slice T false)
      have h₁ := ih (slice T true)
      split
      · rename_i hc
        have hs := card_slice_sum T
        by_cases hz : (slice T false).card = 0
        · rw [Finset.card_eq_zero.mp hz, flagSum_empty]
          omega
        · have hz' : (slice T true).card = 0 := by omega
          rw [Finset.card_eq_zero.mp hz', flagSum_empty]
          omega
      · omega

theorem solution (t : ℕ) (T : Finset (Bits t)) :
    ∑ j ∈ Finset.range (t+1), uniformProb (fun z : Bits t => (T ∩ flag z j).card = 1) < 2 := by
  have h j : uniformProb (fun z : Bits t => (T ∩ flag z j).card = 1) =
      (flagCount T j : ℝ)/(2:ℝ)^t := by
    unfold uniformProb flagCount
    congr 2
    congr 1
    ext z
    simp
  simp only [h]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (flagSum T : ℝ)/(2:ℝ)^t < 2
  apply (div_lt_iff₀ (by positivity)).2
  rw [← pow_succ']
  exact_mod_cast flagSum_lt T
