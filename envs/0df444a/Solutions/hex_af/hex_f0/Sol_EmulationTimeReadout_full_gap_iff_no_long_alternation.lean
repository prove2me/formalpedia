-- Prove2me | solution 1 for EmulationTimeReadout.full_gap_iff_no_long_alternation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:50:39.157634+00:00
-- url     : https://prove2.me/submissions/622298d7-c264-45e4-8908-6ac97b7de3ea

import Mathlib

open scoped BigOperators

namespace FullGapAux

/-- Number of value changes of `T` among the steps `j → j+1` with `j < i`. -/
def chg (T : ℕ → Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if T j = T (j + 1) then 0 else 1

lemma chg_succ (T : ℕ → Bool) (i : ℕ) :
    chg T (i + 1) = chg T i + (if T i = T (i + 1) then 0 else 1) :=
  Finset.sum_range_succ _ _

lemma chg_mono (T : ℕ → Bool) : Monotone (chg T) :=
  monotone_nat_of_le_succ fun i => by rw [chg_succ]; omega

lemma chg_par (T : ℕ → Bool) (i : ℕ) :
    T i = if chg T i % 2 = 0 then T 0 else !T 0 := by
  induction i with
  | zero => simp [chg]
  | succ i ih =>
    rw [chg_succ]
    by_cases h : T i = T (i + 1)
    · rw [if_pos h, Nat.add_zero, ← h]; exact ih
    · rw [if_neg h]
      have h2 : T (i + 1) = !T i := by
        cases h3 : T i <;> cases h4 : T (i + 1) <;> simp_all
      rw [h2, ih]
      rcases Nat.mod_two_eq_zero_or_one (chg T i) with h5 | h5
      · have : (chg T i + 1) % 2 = 1 := by omega
        simp [h5, this]
      · have : (chg T i + 1) % 2 = 0 := by omega
        simp [h5, this]

lemma chg_card {n : ℕ} (takeBin : Fin (n + 1) → Bool) (T : ℕ → Bool)
    (hT : ∀ i : Fin (n + 1), takeBin i = T i) :
    (Finset.univ.filter (fun j : Fin n => takeBin j.castSucc ≠ takeBin j.succ)).card =
      chg T n := by
  rw [Finset.card_filter]
  unfold chg
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [hT, hT, Fin.val_castSucc, Fin.val_succ]
  by_cases h : T j = T (j + 1) <;> simp [h]

lemma half_abs {m : ℕ} (d : Fin m → ℝ) (h0 : ∑ i, d i = 0) :
    (∑ i, |d i|) / 2 = ∑ i, max (d i) 0 := by
  have : ∀ i, |d i| = 2 * max (d i) 0 - d i := by
    intro i
    rcases le_total 0 (d i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
  ring

lemma follow_of_eq {m : ℕ} (d : Fin m → ℝ) (S : Finset (Fin m)) (h0 : ∑ i, d i = 0)
    (h : ∑ i ∈ S, d i = (∑ i, |d i|) / 2) :
    (∀ i, 0 < d i → i ∈ S) ∧ (∀ i, d i < 0 → i ∉ S) := by
  rw [half_abs d h0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)] at h
  have hS : Finset.univ.filter (· ∈ S) = S := by ext; simp
  rw [hS] at h
  have h1 : ∑ i ∈ S, (max (d i) 0 - d i) + ∑ i ∈ Finset.univ.filter (· ∉ S), max (d i) 0 = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have n1 : ∀ i ∈ S, 0 ≤ max (d i) 0 - d i := fun i _ => by
    have := le_max_left (d i) 0; linarith
  have n2 : ∀ i ∈ Finset.univ.filter (· ∉ S), 0 ≤ max (d i) 0 := fun i _ => le_max_right _ _
  have z := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg n1) (Finset.sum_nonneg n2)).1 h1
  have z1 := (Finset.sum_eq_zero_iff_of_nonneg n1).1 z.1
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg n2).1 z.2
  constructor
  · intro i hi
    by_contra hn
    have := z2 i (by simp [hn])
    have := le_max_left (d i) 0
    linarith
  · intro i hi hn
    have := z1 i hn
    have := le_max_right (d i) 0
    linarith

lemma eq_of_follow {m : ℕ} (d : Fin m → ℝ) (S : Finset (Fin m)) (h0 : ∑ i, d i = 0)
    (hpos : ∀ i, 0 < d i → i ∈ S) (hneg : ∀ i, d i < 0 → i ∉ S) :
    ∑ i ∈ S, d i = (∑ i, |d i|) / 2 := by
  rw [half_abs d h0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hS : Finset.univ.filter (· ∈ S) = S := by ext; simp
  rw [hS]
  have a : ∑ i ∈ S, max (d i) 0 = ∑ i ∈ S, d i := by
    apply Finset.sum_congr rfl
    intro i hi
    apply max_eq_left
    by_contra hn
    exact hneg i (lt_of_not_ge hn) hi
  have b : ∑ i ∈ Finset.univ.filter (· ∉ S), max (d i) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply max_eq_right
    by_contra hn
    exact (Finset.mem_filter.1 hi).2 (hpos i (lt_of_not_ge hn))
  rw [a, b, add_zero]

/-- Combinatorial core of the forward direction. -/
lemma no_chain {n b : ℕ} (takeBin : Fin (n + 1) → Bool)
    (hcard : (Finset.univ.filter (fun j : Fin n => takeBin j.castSucc ≠ takeBin j.succ)).card ≤ b)
    (pick : Fin (b + 2) → Fin (n + 1)) (hmono : StrictMono pick)
    (halt : ∀ j : Fin (b + 1), takeBin (pick j.castSucc) ≠ takeBin (pick j.succ)) : False := by
  set T : ℕ → Bool := fun i => if h : i < n + 1 then takeBin ⟨i, h⟩ else false with hT
  have hTv : ∀ i : Fin (n + 1), T i = takeBin i := fun i => by
    show (if h : (i : ℕ) < n + 1 then takeBin ⟨i, h⟩ else false) = takeBin i
    rw [dif_pos i.isLt]
  rw [chg_card takeBin T (fun i => (hTv i).symm)] at hcard
  have key : ∀ k (hk : k < b + 2), k ≤ chg T (pick ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hlt := hmono (show (⟨k, by omega⟩ : Fin (b + 2)) < ⟨k + 1, hk⟩ from by
        rw [Fin.mk_lt_mk]; omega)
      have hal := halt ⟨k, by omega⟩
      have e1 : (⟨k, by omega⟩ : Fin (b + 1)).castSucc = (⟨k, by omega⟩ : Fin (b + 2)) := rfl
      have e2 : (⟨k, by omega⟩ : Fin (b + 1)).succ = (⟨k + 1, hk⟩ : Fin (b + 2)) := rfl
      rw [e1, e2, ← hTv, ← hTv] at hal
      have hle := chg_mono T (le_of_lt (Fin.lt_def.1 hlt))
      have hne : chg T (pick ⟨k, by omega⟩) ≠ chg T (pick ⟨k + 1, hk⟩) := by
        intro heq
        apply hal
        rw [chg_par T (pick ⟨k, by omega⟩), chg_par T (pick ⟨k + 1, hk⟩), heq]
      omega
  have h1 := key (b + 1) (by omega)
  have h2 := chg_mono T (show ((pick ⟨b + 1, by omega⟩ : Fin (n + 1)) : ℕ) ≤ n by
    have := (pick ⟨b + 1, by omega⟩).isLt; omega)
  omega

/-- Greedy rule: follow the sign of the latest nonzero entry, starting from `s0`. -/
noncomputable def greedy (D : ℕ → ℝ) (s0 : Bool) : ℕ → Bool
  | 0 => if D 0 = 0 then s0 else decide (0 < D 0)
  | i + 1 => if D (i + 1) = 0 then greedy D s0 i else decide (0 < D (i + 1))

lemma greedy_nz (D : ℕ → ℝ) (s0 : Bool) (i : ℕ) (h : D i ≠ 0) :
    greedy D s0 i = decide (0 < D i) := by
  cases i with
  | zero => simp [greedy, h]
  | succ i => simp [greedy, h]

lemma greedy_step (D : ℕ → ℝ) (s0 : Bool) (i : ℕ) (h : greedy D s0 i ≠ greedy D s0 (i + 1)) :
    D (i + 1) ≠ 0 := by
  intro hz
  apply h
  simp [greedy, hz]

lemma greedy_init (D : ℕ → ℝ) (f : ℕ) (hz : ∀ j < f, D j = 0) (hf : D f ≠ 0) :
    ∀ i ≤ f, greedy D (decide (0 < D f)) i = decide (0 < D f) := by
  intro i hi
  induction i with
  | zero =>
    by_cases h0 : f = 0
    · subst h0; simp [greedy, hf]
    · simp [greedy, hz 0 (by omega)]
  | succ i ih =>
    by_cases h0 : i + 1 = f
    · subst h0; exact greedy_nz _ _ _ hf
    · simp [greedy, hz (i + 1) (by omega), ih (by omega)]

lemma mul_neg_of_sign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : decide (0 < x) ≠ decide (0 < y)) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [not_lt.2 hx'.le, not_lt.2 hy'.le] at h
  · exact mul_neg_of_neg_of_pos hx' hy'
  · exact mul_neg_of_pos_of_neg hx' hy'
  · simp [hx', hy'] at h

end FullGapAux

open FullGapAux in
theorem solution (n b : Nat) (p q : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) :
    (∃ takeBin : Fin (n + 1) → Bool,
      (Finset.univ.filter (fun j : Fin n => takeBin j.castSucc ≠ takeBin j.succ)).card ≤ b ∧
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => takeBin i = true), (p i - q i)| =
        (∑ i, |p i - q i|) / 2) ↔
    ¬ ∃ pick : Fin (b + 2) → Fin (n + 1), StrictMono pick ∧
      ∀ j : Fin (b + 1),
        (p (pick j.castSucc) - q (pick j.castSucc)) *
        (p (pick j.succ) - q (pick j.succ)) < 0 := by
  set d : Fin (n + 1) → ℝ := fun i => p i - q i with hd
  have h0 : ∑ i, d i = 0 := by simp [hd, Finset.sum_sub_distrib, hpsum, hqsum]
  constructor
  · rintro ⟨takeBin, hcard, habs⟩ ⟨pick, hmono, halt⟩
    set S := Finset.univ.filter (fun i : Fin (n + 1) => takeBin i = true) with hS
    have hmem : ∀ i, i ∈ S ↔ takeBin i = true := fun i => by simp [hS]
    have hnonneg : 0 ≤ (∑ i, |d i|) / 2 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (d i)); linarith
    have hdiff : ∀ i k, d i * d k < 0 → takeBin i ≠ takeBin k := by
      intro i k hik
      rcases (abs_eq hnonneg).1 habs with h | h
      · obtain ⟨hp', hn'⟩ := follow_of_eq d S h0 h
        rcases mul_neg_iff.1 hik with ⟨a, c⟩ | ⟨a, c⟩
        · have := (hmem i).1 (hp' i a)
          have := (hmem k).not.1 (hn' k c)
          simp_all
        · have := (hmem k).1 (hp' k c)
          have := (hmem i).not.1 (hn' i a)
          simp_all
      · have h' : ∑ i ∈ S, (-d) i = (∑ i, |(-d) i|) / 2 := by
          simp only [Pi.neg_apply, Finset.sum_neg_distrib, abs_neg]; linarith
        have h0' : ∑ i, (-d) i = 0 := by simp [Finset.sum_neg_distrib, h0]
        obtain ⟨hp', hn'⟩ := follow_of_eq (-d) S h0' h'
        simp only [Pi.neg_apply, neg_pos, neg_lt_zero] at hp' hn'
        rcases mul_neg_iff.1 hik with ⟨a, c⟩ | ⟨a, c⟩
        · have := (hmem k).1 (hp' k c)
          have := (hmem i).not.1 (hn' i a)
          simp_all
        · have := (hmem i).1 (hp' i a)
          have := (hmem k).not.1 (hn' k c)
          simp_all
    exact no_chain takeBin hcard pick hmono (fun j => hdiff _ _ (halt j))
  · intro hno
    classical
    set D : ℕ → ℝ := fun i => if h : i < n + 1 then d ⟨i, h⟩ else 0 with hDdef
    have hDd : ∀ i : Fin (n + 1), D i = d i := fun i => by
      show (if h : (i : ℕ) < n + 1 then d ⟨i, h⟩ else 0) = d i
      rw [dif_pos i.isLt]
    set s0 : Bool := if h : ∃ i, D i ≠ 0 then decide (0 < D (Nat.find h)) else true with hs0def
    set T := greedy D s0 with hTdef
    set S := Finset.univ.filter (fun i : Fin (n + 1) => T i = true) with hS
    have hnonneg : 0 ≤ (∑ i, |d i|) / 2 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (d i)); linarith
    refine ⟨fun i => T i, ?_, ?_⟩
    · rw [chg_card (fun i => T i) T (fun i => rfl)]
      by_contra hc
      push Not at hc
      apply hno
      have hex : ∃ i, D i ≠ 0 := by
        by_contra hall
        push Not at hall
        have : chg T n = 0 := by
          unfold chg
          apply Finset.sum_eq_zero
          intro j _
          rw [if_pos]
          by_contra hne
          exact greedy_step D s0 j hne (hall _)
        omega
      have hf : D (Nat.find hex) ≠ 0 := Nat.find_spec hex
      have hz : ∀ j < Nat.find hex, D j = 0 := fun j hj => not_not.1 (Nat.find_min hex hj)
      have hs0 : s0 = decide (0 < D (Nat.find hex)) := by rw [hs0def, dif_pos hex]
      have hfn : Nat.find hex < n + 1 := by
        by_contra h
        exact hf (dif_neg h)
      have hinit := greedy_init D (Nat.find hex) hz hf
      rw [← hs0] at hinit
      replace hinit : ∀ i ≤ Nat.find hex, T i = s0 := hinit
      have hgf : chg T (Nat.find hex) = 0 := by
        unfold chg
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [if_pos (by rw [hinit j (by omega), hinit (j + 1) (by omega)])]
      have hT0 : T 0 = s0 := hinit 0 (Nat.zero_le _)
      have hE : ∀ k, ∃ i, min k (b + 1) ≤ chg T i := fun k => ⟨n, by omega⟩
      set P : ℕ → ℕ := fun k => if k = 0 then Nat.find hex else Nat.find (hE k) with hPdef
      have props : ∀ k, k ≤ b + 1 → P k < n + 1 ∧ chg T (P k) = k ∧ D (P k) ≠ 0 := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [hPdef, if_pos]
          exact ⟨hfn, hgf, hf⟩
        · have hP : P k = Nat.find (hE k) := by simp [hPdef, hkpos.ne']
          rw [hP]
          have hm : min k (b + 1) = k := min_eq_left hk
          have hspec : k ≤ chg T (Nat.find (hE k)) := by
            have := Nat.find_spec (hE k); omega
          have hle : Nat.find (hE k) ≤ n := Nat.find_min' (hE k) (by omega)
          have hne0 : Nat.find (hE k) ≠ 0 := by
            intro h
            rw [h] at hspec
            simp [chg] at hspec
            omega
          obtain ⟨i, hi⟩ : ∃ i, Nat.find (hE k) = i + 1 := ⟨Nat.find (hE k) - 1, by omega⟩
          have hmin : ¬ k ≤ chg T i := by
            have := Nat.find_min (hE k) (show i < Nat.find (hE k) by omega); omega
          rw [hi] at hspec hle ⊢
          have hs := chg_succ T i
          have hne : T i ≠ T (i + 1) := by
            intro h
            rw [if_pos h] at hs
            omega
          rw [if_neg hne] at hs
          exact ⟨by omega, by omega, greedy_step D s0 i hne⟩
      refine ⟨fun k => ⟨P k, (props k (by omega)).1⟩, ?_, ?_⟩
      · intro a c hac
        rw [Fin.lt_def] at hac ⊢
        show P a < P c
        by_contra hge
        push Not at hge
        have := chg_mono T hge
        rw [(props c (by omega)).2.1, (props a (by omega)).2.1] at this
        omega
      · intro j
        have hD : ∀ k (hk : k ≤ b + 1), D (P k) = d ⟨P k, (props k hk).1⟩ :=
          fun k hk => dif_pos _
        show d ⟨P j, _⟩ * d ⟨P (j + 1), _⟩ < 0
        rw [← hD j (by omega), ← hD (j + 1) (by omega)]
        apply mul_neg_of_sign (props j (by omega)).2.2 (props (j + 1) (by omega)).2.2
        rw [← greedy_nz D s0 _ (props j (by omega)).2.2,
          ← greedy_nz D s0 _ (props (j + 1) (by omega)).2.2]
        change T (P j) ≠ T (P (j + 1))
        rw [chg_par T (P j), chg_par T (P (j + 1)), (props j (by omega)).2.1,
          (props (j + 1) (by omega)).2.1]
        rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
        · have h' : ((j : ℕ) + 1) % 2 = 1 := by omega
          rw [if_pos h, if_neg (by omega)]
          cases T 0 <;> simp
        · have h' : ((j : ℕ) + 1) % 2 = 0 := by omega
          rw [if_neg (by omega), if_pos h']
          cases T 0 <;> simp
    · have hpos : ∀ i, 0 < d i → i ∈ S := fun i hi => by
        rw [hS, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hDd] at hi
        rw [show T i = _ from greedy_nz D s0 _ hi.ne']
        simp [hi]
      have hneg : ∀ i, d i < 0 → i ∉ S := fun i hi => by
        rw [hS, Finset.mem_filter]
        rintro ⟨_, h⟩
        rw [← hDd] at hi
        rw [show T i = _ from greedy_nz D s0 _ hi.ne] at h
        simp at h
        linarith
      rw [eq_of_follow d S h0 hpos hneg]
      exact abs_of_nonneg hnonneg

