-- Prove2me | solution 1 for InfoRelaxTS.Gap.eq_37_vz_inner_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:20:10.300508+00:00
-- url     : https://prove2.me/submissions/cd0048df-6e9a-4a4d-b630-fbf7975fcec0

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

lemma mem_allocSet' (n : ℕ) (m : Fin K → ℕ) : m ∈ allocSet K n ↔ ∑ b, m b = n := by
  simp [allocSet, Finset.Nat.mem_antidiagonalTuple]

lemma pullsBefore_castSucc {T : ℕ} (s : Fin (T + 1) → Fin K) (t : Fin T) (a : Fin K) :
    pullsBefore s t.castSucc a = pullsBefore (fun i : Fin T => s i.castSucc) t a := by
  unfold pullsBefore
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last T < t.castSucc ∧ s (Fin.last T) = a) := by
    intro h; exact absurd h.1 (not_lt.mpr (Fin.castSucc_lt_last t).le)
  rw [if_neg hlast, add_zero]
  simp only [Fin.castSucc_lt_castSucc_iff]

lemma pullsBefore_last {T : ℕ} (s : Fin (T + 1) → Fin K) (a : Fin K) :
    pullsBefore s (Fin.last T) a = pullCount (fun i : Fin T => s i.castSucc) a := by
  unfold pullsBefore pullCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

lemma pullCount_snoc {T : ℕ} (s : Fin (T + 1) → Fin K) :
    pullCount s = pullCount (fun i : Fin T => s i.castSucc) + Pi.single (s (Fin.last T)) 1 := by
  funext a
  unfold pullCount
  rw [Pi.add_apply, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  by_cases h : s (Fin.last T) = a
  · subst h; simp
  · simp [Ne.symm h, h]

lemma allocPayoff_add_single (m : Fin K → ℕ → ℝ) (n : Fin K → ℕ) (b : Fin K) :
    allocPayoff m (n + Pi.single b 1 : Fin K → ℕ) = allocPayoff m n + m b (n b) := by
  unfold allocPayoff
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase _ (fun a => ∑ i ∈ Finset.range (n a), m a i) (Finset.mem_univ b)]
  have hrest : ∑ a ∈ Finset.univ.erase b, ∑ i ∈ Finset.range ((n + Pi.single b 1 : Fin K → ℕ) a), m a i =
      ∑ a ∈ Finset.univ.erase b, ∑ i ∈ Finset.range (n a), m a i := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase ha), add_zero]
  rw [hrest, Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ]; ring

/-- The V-Zero payoff of an action sequence depends only on its pull counts. -/
theorem sum_payVZ {T : ℕ} (m : Fin K → ℕ → ℝ) (s : Fin T → Fin K) :
    ∑ t, payVZ m s t = allocPayoff m (pullCount s) := by
  induction T with
  | zero =>
    simp [allocPayoff, pullCount]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc, pullCount_snoc, allocPayoff_add_single,
      ← ih (fun i => s i.castSucc)]
    simp only [payVZ, pullsBefore_castSucc, pullsBefore_last]

lemma sum_pullCount {T : ℕ} (s : Fin T → Fin K) : ∑ a, pullCount s a = T := by
  unfold pullCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := s) (fun _ _ => Finset.mem_univ _)]
  simp

/-- Every allocation is the pull-count vector of some action sequence. -/
theorem exists_seq_of_alloc (T : ℕ) (n : Fin K → ℕ) (hn : n ∈ allocSet K T) :
    ∃ s : Fin T → Fin K, pullCount s = n := by
  induction T generalizing n with
  | zero =>
    rw [mem_allocSet'] at hn
    refine ⟨Fin.elim0, ?_⟩
    funext a
    have := (Finset.sum_eq_zero_iff.mp hn) a (Finset.mem_univ a)
    simp [pullCount, this]
  | succ T ih =>
    rw [mem_allocSet'] at hn
    obtain ⟨b, hb⟩ : ∃ b, 1 ≤ n b := by
      by_contra h; push Not at h
      have : ∑ a, n a = 0 := Finset.sum_eq_zero fun a _ => by have := h a; omega
      omega
    have hn' : (n - Pi.single b 1 : Fin K → ℕ) ∈ allocSet K T := by
      rw [mem_allocSet']
      have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ b)
      have hsplit' := Finset.add_sum_erase Finset.univ ((n - Pi.single b 1 : Fin K → ℕ)) (Finset.mem_univ b)
      have hrest : ∑ a ∈ Finset.univ.erase b, ((n - Pi.single b 1 : Fin K → ℕ)) a =
          ∑ a ∈ Finset.univ.erase b, n a :=
        Finset.sum_congr rfl fun a ha => by
          simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase ha)]
      have hb' : ((n - Pi.single b 1 : Fin K → ℕ)) b = n b - 1 := by simp
      omega
    obtain ⟨s', hs'⟩ := ih _ hn'
    refine ⟨Fin.snoc s' b, ?_⟩
    rw [pullCount_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [show (fun i : Fin T => s' i) = s' from rfl, hs']
    funext a
    by_cases h : a = b
    · subst h; simp; omega
    · simp [Pi.single_eq_of_ne h]

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap

/-- Eq. (37): the inner problem of IRS.V-Zero over action sequences equals the allocation
problem `max_{n ∈ 𝒩_T} Σ_a S_{a,n_a}`. -/
theorem solution {K : ℕ} [NeZero K] (T : ℕ) (m : Fin K → ℕ → ℝ) :
    (Finset.univ : Finset (Fin T → Fin K)).sup' Finset.univ_nonempty
        (fun s => ∑ t, payVZ m s t) =
      (allocSet K T).sup' (allocSet_nonempty T) (allocPayoff m) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun s _ => ?_
    rw [sum_payVZ]
    refine Finset.le_sup' _ ?_
    rw [mem_allocSet']; exact sum_pullCount s
  · refine Finset.sup'_le _ _ fun n hn => ?_
    obtain ⟨s, hs⟩ := exists_seq_of_alloc T n hn
    have := Finset.le_sup' (fun s : Fin T → Fin K => ∑ t, payVZ m s t) (Finset.mem_univ s)
    rwa [sum_payVZ, hs] at this

