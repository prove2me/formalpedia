-- Prove2me | solution 1 for GagieRIndex.Locate.run_free
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:56:11.628942+00:00
-- url     : https://prove2.me/submissions/496614a7-29cc-446f-bdec-87e08ee98807

import Mathlib
import Definitions.hex_4b.hex_4d.Def_GagieRIndex_Locate_Core
import Definitions.hex_3e.hex_b8.Def_GagieRIndex_Locate_Phrases

namespace GagieAux

open GagieRIndex.Locate Finset

variable {n σ : ℕ} {T SA : ℕ → ℕ}

lemma suffix_cons (n : ℕ) (T : ℕ → ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    suffix n T i = T i :: suffix n T (i + 1) := by
  unfold suffix
  have : n + 1 - i = (n + 1 - (i + 1)) + 1 := by omega
  rw [this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  congr 1; omega

lemma sa_mono (hSA : IsSuffixArray n T SA) (q q' : ℕ) (hq : 1 ≤ q) (hqq : q < q')
    (hq' : q' ≤ n) : suffix n T (SA q) < suffix n T (SA q') := by
  induction q', hqq using Nat.le_induction with
  | base => exact hSA.2.2 q hq (by omega)
  | succ m hm ih =>
    exact lt_trans (ih (by omega)) (hSA.2.2 m (by omega) (by omega))

lemma sa_lt_iff (hSA : IsSuffixArray n T SA) (q q' : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hq1' : 1 ≤ q') (hqn' : q' ≤ n) :
    suffix n T (SA q) < suffix n T (SA q') ↔ q < q' := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with h' | h'
    · exact lt_asymm h (sa_mono hSA q' q hq1' h' hqn)
    · subst h'; exact lt_irrefl _ h
  · intro h; exact sa_mono hSA q q' hq1 h hqn'

lemma sa_image (hSA : IsSuffixArray n T SA) : (Icc 1 n).image SA = Icc 1 n := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [Finset.mem_Icc] at hq ⊢
    exact hSA.1 q hq.1 hq.2
  · rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact hSA.2.1 (by simpa using hx) (by simpa using hy) hxy

lemma sa_surj (hSA : IsSuffixArray n T SA) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ∃ q, 1 ≤ q ∧ q ≤ n ∧ SA q = i := by
  have : i ∈ (Icc 1 n).image SA := by rw [sa_image hSA]; simp [h1, h2]
  rw [Finset.mem_image] at this
  obtain ⟨q, hq, hqi⟩ := this
  rw [Finset.mem_Icc] at hq
  exact ⟨q, hq.1, hq.2, hqi⟩

lemma sa_inj (hSA : IsSuffixArray n T SA) {q q' : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ n) (h1' : 1 ≤ q')
    (h2' : q' ≤ n) (h : SA q = SA q') : q = q' :=
  hSA.2.1 (by simp [h1, h2]) (by simp [h1', h2']) h

lemma textPos_mem (hSA : IsSuffixArray n T SA) (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ n) :
    1 ≤ textPos n SA q ∧ textPos n SA q ≤ n := by
  have := hSA.1 q h1 h2
  unfold textPos
  split_ifs with h
  · omega
  · omega

lemma bwt_eq (n : ℕ) (T SA : ℕ → ℕ) (q : ℕ) : bwt n T SA q = T (textPos n SA q) := by
  unfold bwt textPos; split_ifs <;> rfl

lemma textPos_inj (hSA : IsSuffixArray n T SA) {q q' : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ n)
    (h1' : 1 ≤ q') (h2' : q' ≤ n) (h : textPos n SA q = textPos n SA q') : q = q' := by
  have a := hSA.1 q h1 h2
  have b := hSA.1 q' h1' h2'
  unfold textPos at h
  apply sa_inj hSA h1 h2 h1' h2'
  split_ifs at h with ha hb hb <;> omega

lemma textPos_surj (hSA : IsSuffixArray n T SA) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ∃ q, 1 ≤ q ∧ q ≤ n ∧ textPos n SA q = j := by
  by_cases hj : j = n
  · obtain ⟨q, a, b, c⟩ := sa_surj hSA 1 le_rfl (by omega)
    exact ⟨q, a, b, by unfold textPos; rw [if_pos c, hj]⟩
  · obtain ⟨q, a, b, c⟩ := sa_surj hSA (j + 1) (by omega) (by omega)
    exact ⟨q, a, b, by unfold textPos; rw [if_neg (by omega), c]; omega⟩

/-- `C[c]` counts text symbols less than `c`. -/
lemma Ccount_eq (hSA : IsSuffixArray n T SA) (c : ℕ) :
    Ccount n T SA c = ((Icc 1 n).filter (fun j => T j < c)).card := by
  unfold Ccount
  apply Finset.card_bij (fun q _ => textPos n SA q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    have := textPos_mem hSA q hq.1.1 hq.1.2
    rw [bwt_eq] at hq
    exact ⟨this, hq.2⟩
  · intro q hq q' hq' h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq hq'
    exact textPos_inj hSA hq.1.1 hq.1.2 hq'.1.1 hq'.1.2 h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨q, a, b, c'⟩ := textPos_surj hSA j hj.1.1 hj.1.2
    refine ⟨q, ?_, c'⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [bwt_eq, c']
    exact ⟨⟨a, b⟩, hj.2⟩

lemma bwt_ge_one (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (q : ℕ) (h1 : 1 ≤ q)
    (h2 : q ≤ n) : 1 ≤ bwt n T SA q := by
  rw [bwt_eq]
  have := textPos_mem hSA q h1 h2
  exact (hT.2.1 _ this.1 this.2).1

lemma bwt_eq_one_iff (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (q : ℕ) (h1 : 1 ≤ q)
    (h2 : q ≤ n) : bwt n T SA q = 1 ↔ SA q = 1 := by
  have := hSA.1 q h1 h2
  unfold bwt
  constructor
  · intro h
    by_contra hc
    rw [if_neg hc] at h
    exact hT.2.2.2 (SA q - 1) (by omega) (by omega) h
  · intro h; rw [if_pos h]; exact hT.2.2.1

/-- the rank of a suffix in the sorted order -/
lemma count_below (hSA : IsSuffixArray n T SA) (q₀ : ℕ) (h1 : 1 ≤ q₀) (h2 : q₀ ≤ n) :
    ((Icc 1 n).filter (fun j => suffix n T j < suffix n T (SA q₀))).card = q₀ - 1 := by
  have : (Icc 1 n).filter (fun j => suffix n T j < suffix n T (SA q₀)) =
      ((Icc 1 n).filter (fun q => q < q₀)).image SA := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨q, qa, qb, rfl⟩ := sa_surj hSA j a b
      exact ⟨q, ⟨⟨qa, qb⟩, (sa_lt_iff hSA q q₀ qa qb h1 h2).mp c⟩, rfl⟩
    · rintro ⟨q, ⟨⟨qa, qb⟩, c⟩, rfl⟩
      exact ⟨hSA.1 q qa qb, (sa_lt_iff hSA q q₀ qa qb h1 h2).mpr c⟩
  rw [this, Finset.card_image_of_injOn]
  · have : (Icc 1 n).filter (fun q => q < q₀) = Ico 1 q₀ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
    exact sa_inj hSA hx.1.1 hx.1.2 hy.1.1 hy.1.2 hxy

/-- Correctness of LF: `SA[LF(p)] = SA[p] - 1` when `SA[p] > 1`. -/
lemma LF_correct (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n) (hgt : 1 < SA p) :
    ∃ q₀, 1 ≤ q₀ ∧ q₀ ≤ n ∧ SA q₀ = SA p - 1 ∧ LF n T SA p = q₀ := by
  have hSp := hSA.1 p hp1 hpn
  set i := SA p with hi
  obtain ⟨q₀, a, b, hq₀⟩ := sa_surj hSA (i - 1) (by omega) (by omega)
  refine ⟨q₀, a, b, hq₀, ?_⟩
  set c := bwt n T SA p with hc
  have hc' : c = T (i - 1) := by rw [hc]; unfold bwt; rw [if_neg (by omega)]
  have hc1 : c ≠ 1 := by
    rw [hc']; exact hT.2.2.2 (i - 1) (by omega) (by omega)
  -- the count below `suffix (i-1)`
  have hcount := count_below hSA q₀ a b
  rw [hq₀] at hcount
  have hsplit : (Icc 1 n).filter (fun j => suffix n T j < suffix n T (i - 1)) =
      (Icc 1 n).filter (fun j => T j < c) ∪
        (Icc 1 n).filter (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hj, h⟩
      rw [suffix_cons n T j hj.1 hj.2, suffix_cons n T (i - 1) (by omega) (by omega),
        show i - 1 + 1 = i by omega, List.cons_lt_cons_iff, ← hc'] at h
      rcases h with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · refine ⟨hj, ?_⟩
        rw [suffix_cons n T j hj.1 hj.2, suffix_cons n T (i - 1) (by omega) (by omega),
          show i - 1 + 1 = i by omega, List.cons_lt_cons_iff, ← hc']
        exact Or.inl h
      · refine ⟨hj, ?_⟩
        rw [suffix_cons n T j hj.1 hj.2, suffix_cons n T (i - 1) (by omega) (by omega),
          show i - 1 + 1 = i by omega, List.cons_lt_cons_iff, ← hc']
        exact Or.inr h
  have hdisj : Disjoint ((Icc 1 n).filter (fun j => T j < c))
      ((Icc 1 n).filter (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, ← Ccount_eq hSA] at hcount
  -- second part equals rank - 1
  have hsecond : ((Icc 1 n).filter (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i)).card =
      ((Icc 1 n).filter (fun q => bwt n T SA q = c ∧ q < p)).card := by
    symm
    apply Finset.card_bij (fun q _ => textPos n SA q)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      have hS1 : SA q ≠ 1 := fun h => hc1 (by
        rw [← hq.2.1]; exact (bwt_eq_one_iff hT hSA q hq.1.1 hq.1.2).mpr h)
      have hSq := hSA.1 q hq.1.1 hq.1.2
      refine ⟨textPos_mem hSA q hq.1.1 hq.1.2, ?_, ?_⟩
      · rw [← bwt_eq n T SA q]; exact hq.2.1
      · unfold textPos; rw [if_neg hS1, show SA q - 1 + 1 = SA q by omega]
        exact (sa_lt_iff hSA q p hq.1.1 hq.1.2 hp1 hpn).mpr hq.2.2
    · intro q hq q' hq' h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq hq'
      exact textPos_inj hSA hq.1.1 hq.1.2 hq'.1.1 hq'.1.2 h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hjn : j ≠ n := by
        intro h; apply hc1; rw [← hj.2.1, h]; exact hT.2.2.1
      obtain ⟨q, qa, qb, hqj⟩ := sa_surj hSA (j + 1) (by omega) (by omega)
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        have htp : textPos n SA q = j := by unfold textPos; rw [if_neg (by omega), hqj]; omega
        refine ⟨⟨qa, qb⟩, by rw [bwt_eq, htp]; exact hj.2.1, ?_⟩
        rw [← hqj] at hj
        exact (sa_lt_iff hSA q p qa qb hp1 hpn).mp hj.2.2
      · unfold textPos; rw [if_neg (by omega), hqj]; omega
  have hrank : rank n T SA p = ((Icc 1 n).filter (fun q => bwt n T SA q = c ∧ q < p)).card + 1 := by
    unfold rank
    have : (Icc 1 p).filter (fun p' => bwt n T SA p' = bwt n T SA p) =
        insert p ((Icc 1 n).filter (fun q => bwt n T SA q = c ∧ q < p)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨a1, a2⟩, h⟩
        rcases Nat.lt_or_eq_of_le a2 with h' | h'
        · exact Or.inr ⟨⟨a1, by omega⟩, h, h'⟩
        · exact Or.inl h'
      · rintro (rfl | ⟨⟨a1, a2⟩, h, h'⟩)
        · exact ⟨⟨hp1, le_rfl⟩, rfl⟩
        · exact ⟨⟨a1, h'.le⟩, h⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  show Ccount n T SA c + rank n T SA p = q₀
  rw [hrank, ← hsecond]
  omega

lemma LF_of_sa_one (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n) (h1 : SA p = 1) : LF n T SA p = 1 := by
  have hb : bwt n T SA p = 1 := (bwt_eq_one_iff hT hSA p hp1 hpn).mpr h1
  unfold LF
  rw [hb]
  have hC : Ccount n T SA 1 = 0 := by
    unfold Ccount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [Finset.mem_Icc] at hq
    have := bwt_ge_one hT hSA q hq.1 hq.2
    omega
  have hr : rank n T SA p = 1 := by
    unfold rank
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a1, a2⟩, h⟩
      rw [hb, bwt_eq_one_iff hT hSA q a1 (by omega)] at h
      exact sa_inj hSA a1 (by omega) hp1 hpn (h.trans h1.symm)
    · rintro rfl; exact ⟨⟨hp1, le_rfl⟩, rfl⟩
  rw [hC, hr]

lemma LF_range (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n) : 1 ≤ LF n T SA p ∧ LF n T SA p ≤ n := by
  by_cases h : SA p = 1
  · rw [LF_of_sa_one hT hSA p hp1 hpn h]; exact ⟨le_rfl, hT.1⟩
  · have := hSA.1 p hp1 hpn
    obtain ⟨q₀, a, b, -, e⟩ := LF_correct hT hSA p hp1 hpn (by omega)
    rw [e]; exact ⟨a, b⟩

end GagieAux

namespace GagieAux

open GagieRIndex.Locate Finset

variable {n σ : ℕ} {T SA : ℕ → ℕ}

lemma rank_step (n : ℕ) (T SA : ℕ → ℕ) (p : ℕ) (hp : 2 ≤ p)
    (hrun : bwt n T SA (p - 1) = bwt n T SA p) : rank n T SA p = rank n T SA (p - 1) + 1 := by
  unfold rank
  rw [hrun]
  have : (Icc 1 p).filter (fun p' => bwt n T SA p' = bwt n T SA p) =
      insert p ((Icc 1 (p - 1)).filter (fun p' => bwt n T SA p' = bwt n T SA p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨a1, a2⟩, h⟩
      rcases Nat.lt_or_eq_of_le a2 with h' | h'
      · exact Or.inr ⟨⟨a1, by omega⟩, h⟩
      · exact Or.inl h'
    · rintro (rfl | ⟨⟨a1, a2⟩, h⟩)
      · exact ⟨⟨by omega, le_rfl⟩, rfl⟩
      · exact ⟨⟨a1, by omega⟩, h⟩
  rw [this, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

lemma LF_step (n : ℕ) (T SA : ℕ → ℕ) (p : ℕ) (hp : 2 ≤ p)
    (hrun : bwt n T SA (p - 1) = bwt n T SA p) : LF n T SA (p - 1) + 1 = LF n T SA p := by
  unfold LF
  rw [rank_step n T SA p hp hrun, hrun]
  ring

/-- inside a run neither position holds `$` -/
lemma sa_gt_one_of_run (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (hp : 2 ≤ p)
    (hpn : p ≤ n) (hrun : bwt n T SA (p - 1) = bwt n T SA p) :
    1 < SA p ∧ 1 < SA (p - 1) := by
  have a := hSA.1 p (by omega) hpn
  have b := hSA.1 (p - 1) (by omega) (by omega)
  constructor
  · by_contra h
    have h1 : SA p = 1 := by omega
    have := (bwt_eq_one_iff hT hSA p (by omega) hpn).mpr h1
    rw [← hrun, bwt_eq_one_iff hT hSA (p - 1) (by omega) (by omega)] at this
    have := sa_inj hSA (by omega) (by omega) (by omega) hpn (this.trans h1.symm)
    omega
  · by_contra h
    have h1 : SA (p - 1) = 1 := by omega
    have := (bwt_eq_one_iff hT hSA (p - 1) (by omega) (by omega)).mpr h1
    rw [hrun, bwt_eq_one_iff hT hSA p (by omega) hpn] at this
    have := sa_inj hSA (by omega) (by omega) (by omega) hpn (h1.trans this.symm)
    omega

lemma SA_LF (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n) (hgt : 1 < SA p) : SA (LF n T SA p) = SA p - 1 := by
  obtain ⟨q₀, -, -, h, e⟩ := LF_correct hT hSA p hp1 hpn hgt
  rw [e, h]

lemma suffix_pred (hSA : IsSuffixArray n T SA) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (hgt : 1 < SA p) : suffix n T (SA p - 1) = bwt n T SA p :: suffix n T (SA p) := by
  have := hSA.1 p hp1 hpn
  rw [suffix_cons n T (SA p - 1) (by omega) (by omega), show SA p - 1 + 1 = SA p by omega]
  unfold bwt; rw [if_neg (by omega)]

end GagieAux

namespace GagieAux

open GagieRIndex.Locate Finset

variable {n σ : ℕ} {T SA : ℕ → ℕ}

lemma iter_range (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (q : ℕ) (h1 : 1 ≤ q)
    (h2 : q ≤ n) (t : ℕ) : 1 ≤ (LF n T SA)^[t] q ∧ (LF n T SA)^[t] q ≤ n := by
  induction t with
  | zero => exact ⟨h1, h2⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact LF_range hT hSA _ ih.1 ih.2

lemma iter_SA (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p ≤ n) (t : ℕ) (ht : t ≤ SA p - 1) : SA ((LF n T SA)^[t] p) = SA p - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have e := ih (by omega)
    have r := iter_range hT hSA p h1 h2 t
    rw [SA_LF hT hSA _ r.1 r.2 (by omega), e]
    omega

lemma no_sample (hT : IsText n σ T) (hSA : IsSuffixArray n T SA) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p ≤ n) (t : ℕ) (ht : t < SA p - 1 - phraseHead n T SA (SA p - 1)) :
    ¬ (IsRunStart n T SA ((LF n T SA)^[t] p) ∨ IsRunEnd n T SA ((LF n T SA)^[t] p)) := by
  intro h
  have r := iter_range hT hSA p h1 h2 t
  have e := iter_SA hT hSA p h1 h2 t (by omega)
  have htp : textPos n SA ((LF n T SA)^[t] p) = SA p - 1 - t := by
    unfold textPos; rw [if_neg (by omega), e]; omega
  have hmem : SA p - 1 - t ∈ (sampled n T SA).filter (· ≤ SA p - 1) := by
    rw [Finset.mem_filter]
    refine ⟨?_, by omega⟩
    unfold sampled
    rw [Finset.mem_image]
    exact ⟨_, by rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨r, h⟩, htp⟩
  have := Finset.le_sup (f := id) hmem
  unfold phraseHead at ht
  simp only [id] at this
  omega

end GagieAux

open GagieRIndex.Locate

theorem solution (n σ : ℕ) (T SA : ℕ → ℕ)
    (hT : IsText n σ T) (hSA : IsSuffixArray n T SA)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    let k := SA p - 1
    let i := phraseHead n T SA k
    ∀ t < k - i,
      (2 ≤ p → (LF n T SA)^[t] (p - 1) + 1 = (LF n T SA)^[t] p ∧
          bwt n T SA ((LF n T SA)^[t] (p - 1)) = bwt n T SA ((LF n T SA)^[t] p)) ∧
      (p < n → (LF n T SA)^[t] (p + 1) = (LF n T SA)^[t] p + 1 ∧
          bwt n T SA ((LF n T SA)^[t] (p + 1)) = bwt n T SA ((LF n T SA)^[t] p)) := by
  intro k i
  -- part 1
  have part1 : 2 ≤ p → ∀ t, t ≤ k - i → (LF n T SA)^[t] (p - 1) + 1 = (LF n T SA)^[t] p ∧
      (t < k - i → bwt n T SA ((LF n T SA)^[t] (p - 1)) = bwt n T SA ((LF n T SA)^[t] p)) := by
    intro hp2 t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp; omega, fun ht => ?_⟩
      by_contra hne
      apply GagieAux.no_sample hT hSA p hp1 hpn 0 ht
      left
      refine ⟨hp1, hpn, Or.inr ?_⟩
      simpa [show p - 1 = p - 1 from rfl] using hne
    | succ t ih =>
      intro ht
      obtain ⟨heq, hb⟩ := ih (by omega)
      have hbt := hb (by omega)
      have r := GagieAux.iter_range hT hSA (p - 1) (by omega) (by omega) t
      have r' := GagieAux.iter_range hT hSA p hp1 hpn t
      have hq : (LF n T SA)^[t] p - 1 = (LF n T SA)^[t] (p - 1) := by omega
      have hrun : bwt n T SA ((LF n T SA)^[t] p - 1) = bwt n T SA ((LF n T SA)^[t] p) := by
        rw [hq]; exact hbt
      have hstep := GagieAux.LF_step n T SA _ (by omega) hrun
      rw [hq] at hstep
      have heq' : (LF n T SA)^[t + 1] (p - 1) + 1 = (LF n T SA)^[t + 1] p := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hstep
      refine ⟨heq', fun ht' => ?_⟩
      by_contra hne
      apply GagieAux.no_sample hT hSA p hp1 hpn (t + 1) ht'
      left
      have r2 := GagieAux.iter_range hT hSA (p - 1) (by omega) (by omega) (t + 1)
      have r2' := GagieAux.iter_range hT hSA p hp1 hpn (t + 1)
      refine ⟨r2'.1, r2'.2, Or.inr ?_⟩
      rw [show (LF n T SA)^[t + 1] p - 1 = (LF n T SA)^[t + 1] (p - 1) by omega]
      exact hne
  have part2 : p < n → ∀ t, t ≤ k - i → (LF n T SA)^[t] (p + 1) = (LF n T SA)^[t] p + 1 ∧
      (t < k - i → bwt n T SA ((LF n T SA)^[t] (p + 1)) = bwt n T SA ((LF n T SA)^[t] p)) := by
    intro hpl t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp, fun ht => ?_⟩
      by_contra hne
      apply GagieAux.no_sample hT hSA p hp1 hpn 0 ht
      right
      exact ⟨hp1, hpn, Or.inr (by simpa using hne)⟩
    | succ t ih =>
      intro ht
      obtain ⟨heq, hb⟩ := ih (by omega)
      have hbt := hb (by omega)
      have r := GagieAux.iter_range hT hSA (p + 1) (by omega) (by omega) t
      have r' := GagieAux.iter_range hT hSA p hp1 hpn t
      have hrun : bwt n T SA ((LF n T SA)^[t] (p + 1) - 1) = bwt n T SA ((LF n T SA)^[t] (p + 1)) := by
        rw [heq, show (LF n T SA)^[t] p + 1 - 1 = (LF n T SA)^[t] p by omega, ← heq]
        exact hbt.symm
      have hstep := GagieAux.LF_step n T SA _ (by omega) hrun
      rw [show (LF n T SA)^[t] (p + 1) - 1 = (LF n T SA)^[t] p by omega] at hstep
      have heq' : (LF n T SA)^[t + 1] (p + 1) = (LF n T SA)^[t + 1] p + 1 := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hstep.symm
      refine ⟨heq', fun ht' => ?_⟩
      by_contra hne
      apply GagieAux.no_sample hT hSA p hp1 hpn (t + 1) ht'
      right
      have r2 := GagieAux.iter_range hT hSA (p + 1) (by omega) (by omega) (t + 1)
      have r2' := GagieAux.iter_range hT hSA p hp1 hpn (t + 1)
      refine ⟨r2'.1, r2'.2, Or.inr ?_⟩
      rw [← heq']
      exact hne
  intro t ht
  exact ⟨fun hp2 => ⟨(part1 hp2 t ht.le).1, (part1 hp2 t ht.le).2 ht⟩,
    fun hpl => ⟨(part2 hpl t ht.le).1, (part2 hpl t ht.le).2 ht⟩⟩
