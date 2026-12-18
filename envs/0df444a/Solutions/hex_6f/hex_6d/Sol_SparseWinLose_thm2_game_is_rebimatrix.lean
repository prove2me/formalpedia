-- Prove2me | solution 1 for SparseWinLose.thm2_game_is_rebimatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:50:43.914753+00:00
-- url     : https://prove2.me/submissions/51173d07-091a-4fd3-8705-453229566e62

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses

set_option autoImplicit false
namespace SparseWinLose.CntT
open scoped BigOperators

lemma cnt_le_card {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (T : Finset (Fin N))
    (h : ∀ c, v c ∈ S → c ∈ T) : cnt v S ≤ T.card := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact h c hc

lemma cnt_le_add {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ) (T : Finset (Fin N))
    (f : Fin M → Fin N) (h : ∀ c, v c ∈ S → c ∈ T ∨ ∃ i, w i ∈ S' ∧ f i = c) :
    cnt v S ≤ T.card + cnt w S' := by
  classical
  unfold cnt
  calc (Finset.univ.filter (fun i => v i ∈ S)).card
      ≤ (T ∪ (Finset.univ.filter (fun i => w i ∈ S')).image f).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases h c hc with h1 | ⟨i, hi, rfl⟩
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
    _ ≤ T.card + ((Finset.univ.filter (fun i => w i ∈ S')).image f).card := Finset.card_union_le _ _
    _ ≤ T.card + (Finset.univ.filter (fun i => w i ∈ S')).card := by
        gcongr; exact Finset.card_image_le

lemma cnt_le_map {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin N → Fin M) (hf : ∀ c, v c ∈ S → w (f c) ∈ S')
    (hinj : ∀ c c', v c ∈ S → v c' ∈ S → f c = f c' → c = c') : cnt v S ≤ cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  simpa using hf c hc

lemma cnt_eq_of_bij {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin M → Fin N) (hf : ∀ i, w i ∈ S' → v (f i) ∈ S)
    (hinj : ∀ i i', w i ∈ S' → w i' ∈ S' → f i = f i' → i = i')
    (hsurj : ∀ c, v c ∈ S → ∃ i, w i ∈ S' ∧ f i = c) : cnt v S = cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc; exact hsurj c hc
  · rintro ⟨i, hi, rfl⟩; exact hf i hi

lemma cnt_mono {N : ℕ} (v : Fin N → ℝ) {S S' : Set ℝ} (h : S ⊆ S') : cnt v S ≤ cnt v S' := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact h hc

lemma exists_of_cnt_pos {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : 0 < cnt v S) : ∃ i, v i ∈ S := by
  classical
  unfold cnt at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, by simpa using hi⟩

lemma cnt_eq_zero {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : ∀ i, v i ∉ S) : cnt v S = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact h i

lemma cnt_one_unique {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : cnt v S = 1) :
    ∃ x, v x ∈ S ∧ ∀ c, v c ∈ S → c = x := by
  classical
  unfold cnt at h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x, ?_, fun c hc => ?_⟩
  · have : x ∈ Finset.univ.filter (fun i => v i ∈ S) := by rw [hx]; simp
    simpa using this
  · have : c ∈ Finset.univ.filter (fun i => v i ∈ S) := by simpa using hc
    rw [hx] at this; simpa using this

lemma cnt_one_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x : Fin N) (h : ∀ c, v c ∈ S ↔ c = x) :
    cnt v S = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h c

end SparseWinLose.CntT

namespace SparseWinLose.CntT

lemma cnt_le_add_map {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ) (T : Finset (Fin N))
    (g : Fin N → Fin M) (hg : ∀ c, v c ∈ S → c ∉ T → w (g c) ∈ S')
    (hinj : ∀ c c', v c ∈ S → c ∉ T → v c' ∈ S → c' ∉ T → g c = g c' → c = c') :
    cnt v S ≤ T.card + cnt w S' := by
  classical
  unfold cnt
  have hsplit : Finset.univ.filter (fun i => v i ∈ S) ⊆
      T ∪ (Finset.univ.filter (fun i => v i ∈ S ∧ i ∉ T)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hT : c ∈ T
    · exact Finset.mem_union_left _ hT
    · exact Finset.mem_union_right _ (by simp [hc, hT])
  refine le_trans (Finset.card_le_card hsplit) (le_trans (Finset.card_union_le _ _) ?_)
  gcongr
  rw [← Finset.card_image_of_injOn (f := g) (fun c hc c' hc' e => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
    exact hinj c c' hc.1 hc.2 hc'.1 hc'.2 e)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, ⟨hc, hcT⟩, rfl⟩ := hx
  simpa using hg c hc hcT

lemma cnt_pair {N : ℕ} (v : Fin N → ℝ) (a b : ℝ) (hab : a ≠ b) :
    cnt v {a, b} = cnt v {a} + cnt v {b} := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [or_comm]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at h1 h2
    exact hab (h1.symm.trans h2)

end SparseWinLose.CntT
namespace SparseWinLose.CntT
lemma cnt_two_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x y : Fin N) (hxy : x ≠ y)
    (h : ∀ c, v c ∈ S ↔ c = x ∨ c = y) : cnt v S = 2 := by
  classical
  unfold cnt
  rw [Finset.card_eq_two]
  refine ⟨x, y, hxy, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact h c
lemma cnt_le_of_imp {N : ℕ} (v : Fin N → ℝ) (S S' : Set ℝ) (h : ∀ c, v c ∈ S → v c ∈ S') :
    cnt v S ≤ cnt v S' :=
  cnt_le_map v v S S' id h (fun _ _ _ _ e => e)
lemma cnt_union_le {N : ℕ} (v : Fin N → ℝ) (S S' : Set ℝ) : cnt v (S ∪ S') ≤ cnt v S + cnt v S' := by
  classical
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, Finset.mem_union] at hc ⊢
  exact hc
end SparseWinLose.CntT

namespace SparseWinLose.ClassPf
open SparseWinLose.CntT Thm2

lemma col_sparse {N : ℕ} (v : Fin N → ℝ) (h : Re52Col v) : cnt v {a | a ≠ 0} ≤ 3 := by
  rcases h with ⟨hv, h1⟩ | ⟨hv, h8, h12⟩
  · have := cnt_le_of_imp v {a | a ≠ 0} {1} (fun c hc => by
      rcases hv c with h | h
      · exact absurd h hc
      · exact h)
    omega
  · have h1 := cnt_le_of_imp v {a | a ≠ 0} ({8} ∪ {1, 2}) (fun c hc => by
      have := hv c
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases this with h | h | h | h
      · exact absurd h hc
      all_goals simp [h])
    have := cnt_union_le v {8} {1, 2}
    omega

lemma row_sparse {N : ℕ} (v : Fin N → ℝ) (h : Re52Row v) : cnt v {a | a ≠ 0} ≤ 3 := by
  rcases h with ⟨hv, h1⟩ | ⟨hv, h8⟩
  · have := cnt_le_of_imp v {a | a ≠ 0} {1, 2} (fun c hc => by
      have := hv c
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
      rcases this with h | h | h
      · exact absurd h hc
      all_goals simp [h])
    omega
  · have := cnt_le_of_imp v {a | a ≠ 0} {8} (fun c hc => by
      rcases hv c with h | h
      · exact absurd h hc
      · exact h)
    omega

lemma idx_p {n α : ℕ} (h : α < 2 * n) : idx n α = α / 2 := if_pos h
lemma idx_s {n α : ℕ} (h : ¬ α < 2 * n) : idx n α = α - n := if_neg h

lemma mod_iff (x N d : ℕ) (hx : x < 2 * N) (hd : d < N) : x % N = d ↔ x = d ∨ x = d + N := by
  constructor
  · intro h
    by_cases hl : x < N
    · left; rw [Nat.mod_eq_of_lt hl] at h; exact h
    · right
      have : x % N = x - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (h | h)
    · subst h; exact Nat.mod_eq_of_lt hd
    · subst h; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-- The generic matrix shape of Theorem 2's `A` and `Bᵀ`. -/
def Mg (n : ℕ) (H : Fin n → Fin n → Fin 2 → Fin 2 → ℝ) (d : ℕ) (r c : Fin (3 * n + 2)) : ℝ :=
  if h : r.val < 2 * n ∧ c.val < 2 * n then
    H ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
  else if (idx n c.val + (2 * n + 2) - idx n r.val) % (2 * n + 2) = d then
    (if 2 * n ≤ r.val ∧ c.val < 2 * n then 8 else 1)
  else 0

section
variable {n : ℕ} (H : Fin n → Fin n → Fin 2 → Fin 2 → ℝ) (d : ℕ)

lemma idx_lt (α : Fin (3 * n + 2)) : idx n α.val < 2 * n + 2 := by
  unfold idx; split_ifs <;> omega

lemma entry_np (r c : Fin (3 * n + 2)) (h : ¬ (r.val < 2 * n ∧ c.val < 2 * n)) (hd : d < 2 * n + 2) :
    Mg n H d r c = if (idx n c.val + (2 * n + 2) - idx n r.val = d ∨
      idx n c.val + (2 * n + 2) - idx n r.val = d + (2 * n + 2)) then
      (if 2 * n ≤ r.val ∧ c.val < 2 * n then 8 else 1) else 0 := by
  unfold Mg
  rw [dif_neg h]
  exact if_congr (mod_iff _ _ _ (by have := idx_lt r; have := idx_lt c; omega) hd) rfl rfl

lemma entry_pp (r c : Fin (3 * n + 2)) (hr : r.val < 2 * n) (hc : c.val < 2 * n) :
    Mg n H d r c = H ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩
      ⟨c.val % 2, by omega⟩ := by
  unfold Mg; rw [dif_pos ⟨hr, hc⟩]

lemma diag_unique_col (K : Fin 2 → Fin 2 → ℝ)
    (h2 : (K 0 1 = 0 ∧ K 1 0 = 0) ∨ (K 0 0 = 0 ∧ K 1 1 = 0)) (s s' t : Fin 2)
    (hs : K s t ≠ 0) (hs' : K s' t ≠ 0) : s = s' := by
  fin_cases s <;> fin_cases s' <;> fin_cases t <;> simp_all

lemma diag_unique_row (K : Fin 2 → Fin 2 → ℝ)
    (h2 : (K 0 1 = 0 ∧ K 1 0 = 0) ∨ (K 0 0 = 0 ∧ K 1 1 = 0)) (s t t' : Fin 2)
    (ht : K s t ≠ 0) (ht' : K s t' ≠ 0) : t = t' := by
  fin_cases s <;> fin_cases t <;> fin_cases t' <;> simp_all

/-- the primary-block entry of row `r`, column block `j`, column bit `t` (0 if `r` secondary) -/
noncomputable def Hr (r : Fin (3 * n + 2)) (j : Fin n) (t : Fin 2) : ℝ :=
  if h : r.val < 2 * n then H ⟨r.val / 2, by omega⟩ j ⟨r.val % 2, by omega⟩ t else 0
noncomputable def Hc (i : Fin n) (s : Fin 2) (c : Fin (3 * n + 2)) : ℝ :=
  if h : c.val < 2 * n then H i ⟨c.val / 2, by omega⟩ s ⟨c.val % 2, by omega⟩ else 0

lemma colH_card (h2 : ∀ i j, (H i j 0 1 = 0 ∧ H i j 1 0 = 0) ∨ (H i j 0 0 = 0 ∧ H i j 1 1 = 0))
    (h4 : ∀ j, (Finset.univ.filter (fun i => H i j ≠ 0)).card ≤ 2) (j : Fin n) (t : Fin 2) :
    (Finset.univ.filter (fun r : Fin (3 * n + 2) => Hr H r j t ≠ 0)).card ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Finset.card_eq_zero.2]; · omega
    rw [Finset.filter_eq_empty_iff]
    intro r _ hr; apply hr; unfold Hr; rw [dif_neg (by omega)]
  refine le_trans (Finset.card_le_card_of_injOn (fun r => (⟨r.val / 2 % n, Nat.mod_lt _ hn⟩ : Fin n))
    ?_ ?_) (h4 j)
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    unfold Hr at hr
    split_ifs at hr with h
    · intro e
      apply hr
      have : (⟨r.val / 2 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨r.val / 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [this] at e; rw [e]; rfl
    · exact absurd rfl hr
  · intro r hr r' hr' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr hr'
    unfold Hr at hr hr'
    split_ifs at hr hr' with h h'
    · have e1 : r.val / 2 = r'.val / 2 := by
        have := congrArg Fin.val e; simp only at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      have hi : (⟨r'.val / 2, by omega⟩ : Fin n) = ⟨r.val / 2, by omega⟩ := Fin.ext e1.symm
      rw [hi] at hr'
      have := diag_unique_col (H ⟨r.val / 2, by omega⟩ j) (h2 _ _) _ _ t hr hr'
      have e2 : r.val % 2 = r'.val % 2 := congrArg Fin.val this
      exact Fin.ext (by omega)
    all_goals exact absurd rfl ‹_›

lemma rowH_card (h2 : ∀ i j, (H i j 0 1 = 0 ∧ H i j 1 0 = 0) ∨ (H i j 0 0 = 0 ∧ H i j 1 1 = 0))
    (h3 : ∀ i, (Finset.univ.filter (fun j => H i j ≠ 0)).card ≤ 2) (i : Fin n) (s : Fin 2) :
    (Finset.univ.filter (fun c : Fin (3 * n + 2) => Hc H i s c ≠ 0)).card ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Finset.card_eq_zero.2]; · omega
    rw [Finset.filter_eq_empty_iff]
    intro r _ hr; apply hr; unfold Hc; rw [dif_neg (by omega)]
  refine le_trans (Finset.card_le_card_of_injOn (fun r => (⟨r.val / 2 % n, Nat.mod_lt _ hn⟩ : Fin n))
    ?_ ?_) (h3 i)
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    unfold Hc at hr
    split_ifs at hr with h
    · intro e
      apply hr
      have : (⟨r.val / 2 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨r.val / 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [this] at e; rw [e]; rfl
    · exact absurd rfl hr
  · intro r hr r' hr' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr hr'
    unfold Hc at hr hr'
    split_ifs at hr hr' with h h'
    · have e1 : r.val / 2 = r'.val / 2 := by
        have := congrArg Fin.val e; simp only at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      have hi : (⟨r'.val / 2, by omega⟩ : Fin n) = ⟨r.val / 2, by omega⟩ := Fin.ext e1.symm
      rw [hi] at hr'
      have := diag_unique_row (H i ⟨r.val / 2, by omega⟩) (h2 _ _) s _ _ hr hr'
      have e2 : r.val % 2 = r'.val % 2 := congrArg Fin.val this
      exact Fin.ext (by omega)
    all_goals exact absurd rfl ‹_›

variable (h1 : ∀ i j s t, H i j s t = 0 ∨ H i j s t = 1 ∨ H i j s t = 2)
  (h2 : ∀ i j, (H i j 0 1 = 0 ∧ H i j 1 0 = 0) ∨ (H i j 0 0 = 0 ∧ H i j 1 1 = 0))
  (h3 : ∀ i, (Finset.univ.filter (fun j => H i j ≠ 0)).card ≤ 2)
  (h4 : ∀ j, (Finset.univ.filter (fun i => H i j ≠ 0)).card ≤ 2)
  (hd1 : n ≤ d) (hd2 : d ≤ n + 1)
include h1 h2 h3 h4 hd1 hd2

lemma col_prim (c : Fin (3 * n + 2)) (hc : c.val < 2 * n) : Re52Col (fun r => Mg n H d r c) := by
  have hrs : c.val / 2 + 3 * n + 2 - d < 3 * n + 2 := by omega
  let rs : Fin (3 * n + 2) := ⟨c.val / 2 + 3 * n + 2 - d, hrs⟩
  have esec : ∀ r : Fin (3 * n + 2), ¬ r.val < 2 * n → Mg n H d r c = if r = rs then 8 else 0 := by
    intro r hr
    rw [entry_np H d r c (by omega) (by omega), idx_p hc, idx_s hr]
    by_cases e : r = rs
    · have : r.val = c.val / 2 + 3 * n + 2 - d := congrArg Fin.val e
      rw [if_pos (by omega), if_pos ⟨by omega, hc⟩, if_pos e]
    · have : r.val ≠ c.val / 2 + 3 * n + 2 - d := fun h => e (Fin.ext h)
      rw [if_neg (by omega), if_neg e]
  right
  refine ⟨fun r => ?_, ?_, ?_⟩
  · by_cases hr : r.val < 2 * n
    · simp only [entry_pp H d r c hr hc]
      rcases h1 ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
        with h | h | h <;> rw [h] <;> simp
    · simp only [esec r hr]; split_ifs <;> simp
  · apply cnt_one_of _ _ rs
    intro r
    by_cases hr : r.val < 2 * n
    · simp only [entry_pp H d r c hr hc, Set.mem_singleton_iff]
      have : r ≠ rs := fun e => by have := congrArg Fin.val e; simp [rs] at this; omega
      simp only [this, iff_false]
      rcases h1 ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
        with h | h | h <;> rw [h] <;> norm_num
    · simp only [esec r hr, Set.mem_singleton_iff]
      split_ifs with e <;> simp [e]
  · refine le_trans (cnt_le_card _ _ _ ?_) (colH_card H h2 h4 ⟨c.val / 2, by omega⟩ ⟨c.val % 2, by omega⟩)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrp : r.val < 2 * n
    · unfold Hr; rw [dif_pos hrp]
      simp only [entry_pp H d r c hrp hc] at hr
      intro e; rw [e] at hr; simp at hr
    · simp only [esec r hrp] at hr
      split_ifs at hr <;> simp at hr <;> norm_num at hr

lemma col_sec (c : Fin (3 * n + 2)) (hc : ¬ c.val < 2 * n) : Re52Col (fun r => Mg n H d r c) := by
  -- the row index hit: ι
  set ι : ℕ := if d ≤ c.val - n then c.val - n - d else c.val - n + (2 * n + 2) - d with hι
  have hιlt : ι < 2 * n + 2 := by rw [hι]; split_ifs <;> omega
  have ent : ∀ r : Fin (3 * n + 2), Mg n H d r c = if idx n r.val = ι then 1 else 0 := by
    intro r
    rw [entry_np H d r c (by omega) (by omega), idx_s hc]
    have := idx_lt r
    by_cases e : idx n r.val = ι
    · rw [if_pos (by rw [hι] at e; split_ifs at e <;> omega), if_neg (by omega), if_pos e]
    · rw [if_neg (by rw [hι] at e; split_ifs at e <;> omega), if_neg e]
  left
  refine ⟨fun r => by
    show Mg n H d r c = 0 ∨ Mg n H d r c = 1
    rw [ent r]; split_ifs <;> simp, ?_⟩
  by_cases hp : ι < n
  · right
    apply cnt_two_of _ _ ⟨2 * ι, by omega⟩ ⟨2 * ι + 1, by omega⟩ (fun e => by
      have := congrArg Fin.val e; simp at this)
    intro r
    simp only [ent r, Set.mem_singleton_iff]
    constructor
    · intro h
      have e : idx n r.val = ι := by by_contra e; rw [if_neg e] at h; norm_num at h
      unfold idx at e
      split_ifs at e with hr
      · rcases Nat.even_or_odd' r.val with ⟨k, hk | hk⟩
        · left; exact Fin.ext (by simp; omega)
        · right; exact Fin.ext (by simp; omega)
      · omega
    · rintro (e | e) <;> subst e <;> rw [if_pos (by unfold idx; simp only [Fin.val_mk]; split_ifs <;> omega)]
  · left
    apply cnt_one_of _ _ ⟨ι + n, by omega⟩
    intro r
    simp only [ent r, Set.mem_singleton_iff]
    constructor
    · intro h
      have e : idx n r.val = ι := by by_contra e; rw [if_neg e] at h; norm_num at h
      unfold idx at e
      split_ifs at e with hr
      · omega
      · exact Fin.ext (by simp; omega)
    · rintro e; subst e; rw [if_pos (by unfold idx; simp only [Fin.val_mk]; split_ifs <;> omega)]

lemma row_prim (r : Fin (3 * n + 2)) (hr : r.val < 2 * n) : Re52Row (Mg n H d r) := by
  have hcs : r.val / 2 + d + n < 3 * n + 2 := by omega
  let cs : Fin (3 * n + 2) := ⟨r.val / 2 + d + n, hcs⟩
  have esec : ∀ c : Fin (3 * n + 2), ¬ c.val < 2 * n → Mg n H d r c = if c = cs then 1 else 0 := by
    intro c hc
    rw [entry_np H d r c (by omega) (by omega), idx_p hr, idx_s hc]
    by_cases e : c = cs
    · have : c.val = r.val / 2 + d + n := congrArg Fin.val e
      rw [if_pos (by omega), if_neg (by omega), if_pos e]
    · have : c.val ≠ r.val / 2 + d + n := fun h => e (Fin.ext h)
      rw [if_neg (by omega), if_neg e]
  left
  refine ⟨fun c => ?_, ?_⟩
  · by_cases hc : c.val < 2 * n
    · simp only [entry_pp H d r c hr hc]
      rcases h1 ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
        with h | h | h <;> rw [h] <;> simp
    · simp only [esec c hc]; split_ifs <;> simp
  · have hT := rowH_card H h2 h3 ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩
    refine le_trans (cnt_le_card _ _ ((Finset.univ.filter
      (fun c : Fin (3 * n + 2) => Hc H ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ c ≠ 0)) ∪ {cs}) ?_)
      (le_trans (Finset.card_union_le _ _) (by rw [Finset.card_singleton]; omega))
    intro c hcv
    by_cases hc : c.val < 2 * n
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold Hc; rw [dif_pos hc]
      simp only [entry_pp H d r c hr hc] at hcv
      intro e; rw [e] at hcv; simp at hcv
    · apply Finset.mem_union_right
      simp only [esec c hc] at hcv
      split_ifs at hcv with e
      · simp [e]
      · simp at hcv

lemma row_sec (r : Fin (3 * n + 2)) (hr : ¬ r.val < 2 * n) : Re52Row (Mg n H d r) := by
  set ι : ℕ := if r.val - n + d < 2 * n + 2 then r.val - n + d else r.val - n + d - (2 * n + 2) with hι
  have hιlt : ι < 2 * n + 2 := by rw [hι]; split_ifs <;> omega
  have ent : ∀ c : Fin (3 * n + 2), Mg n H d r c =
      if idx n c.val = ι then (if c.val < 2 * n then 8 else 1) else 0 := by
    intro c
    rw [entry_np H d r c (by omega) (by omega), idx_s hr]
    have := idx_lt c
    by_cases e : idx n c.val = ι
    · rw [if_pos (by rw [hι] at e; split_ifs at e <;> omega), if_pos e]
      by_cases hc : c.val < 2 * n
      · rw [if_pos ⟨by omega, hc⟩, if_pos hc]
      · rw [if_neg (by omega), if_neg hc]
    · rw [if_neg (by rw [hι] at e; split_ifs at e <;> omega), if_neg e]
  by_cases hp : ι < n
  · right
    refine ⟨fun c => ?_, ?_⟩
    · rw [ent c]
      split_ifs with e hc
      · right; rfl
      · exfalso; unfold idx at e; split_ifs at e <;> omega
      · left; rfl
    · apply cnt_two_of _ _ ⟨2 * ι, by omega⟩ ⟨2 * ι + 1, by omega⟩ (fun e => by
        have := congrArg Fin.val e; simp at this)
      intro c
      simp only [ent c, Set.mem_singleton_iff]
      constructor
      · intro h
        have e : idx n c.val = ι := by by_contra e; rw [if_neg e] at h; norm_num at h
        unfold idx at e
        split_ifs at e with hc
        · rcases Nat.even_or_odd' c.val with ⟨k, hk | hk⟩
          · left; exact Fin.ext (by simp; omega)
          · right; exact Fin.ext (by simp; omega)
        · omega
      · rintro (e | e) <;> subst e <;>
          rw [if_pos (by unfold idx; simp only [Fin.val_mk]; split_ifs <;> omega),
            if_pos (by simp only [Fin.val_mk]; omega)]
  · left
    refine ⟨fun c => ?_, ?_⟩
    · rw [ent c]
      split_ifs with e hc
      · exfalso; unfold idx at e; split_ifs at e <;> omega
      · simp
      · simp
    · refine le_trans (cnt_le_card _ _ {⟨ι + n, by omega⟩} ?_) (by simp)
      intro c hc
      simp only [ent c] at hc
      by_cases e : idx n c.val = ι
      · have e' := e
        unfold idx at e'
        split_ifs at e' with h
        · omega
        · simp only [Finset.mem_singleton]; exact Fin.ext (by simp only [Fin.val_mk]; omega)
      · rw [if_neg e] at hc; simp at hc

lemma Mg_side : Re52Side (fun r c => Mg n H d r c) := by
  have hcol : ∀ c, Re52Col (fun r => Mg n H d r c) := fun c => by
    by_cases hc : c.val < 2 * n
    · exact col_prim H d h1 h2 h3 h4 hd1 hd2 c hc
    · exact col_sec H d h1 h2 h3 h4 hd1 hd2 c hc
  have hrow : ∀ r, Re52Row (Mg n H d r) := fun r => by
    by_cases hr : r.val < 2 * n
    · exact row_prim H d h1 h2 h3 h4 hd1 hd2 r hr
    · exact row_sec H d h1 h2 h3 h4 hd1 hd2 r hr
  refine ⟨fun r c => ?_, ⟨fun r => row_sparse _ (hrow r), fun c => col_sparse _ (hcol c)⟩, hcol, hrow⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold Mg
  split_ifs
  · rcases h1 ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
      with h | h | h <;> simp [h]
  all_goals norm_num

end
end SparseWinLose.ClassPf

namespace SparseWinLose.ClassPf
open Thm2

lemma int_cond (a b N d : ℕ) (ha : a < N) (hd : d < N) :
    ((b : ℤ) - (a : ℤ)) % (N : ℤ) = (d : ℤ) ↔ (b + N - a) % N = d := by
  have e : (((b + N - a : ℕ) : ℤ)) = ((b : ℤ) - a) + N := by omega
  rw [show ((b : ℤ) - a) % N = ((b + N - a : ℕ) : ℤ) % N by rw [e, Int.add_emod_right]]
  rw [← Int.natCast_mod]
  exact_mod_cast Iff.rfl

lemma gameA_eq (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ) :
    gameA n G = fun r c => Mg n (fun i j => G (Sum.inl i) (Sum.inr j)) (n + 1) r c := by
  funext r c
  unfold gameA Mg
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | rfl
    | (exfalso
       have hi := idx_lt r; have hj := idx_lt c
       have := (int_cond (idx n r.val) (idx n c.val) (2 * n + 2) (n + 1) hi (by omega))
       push_cast at this
       first | exact ‹¬ _› (this.1 ‹_›) | exact ‹¬ _› (this.2 ‹_›))


lemma cond_swap (a b n : ℕ) (hn : 1 ≤ n) (ha : a < 2 * n + 2) (hb : b < 2 * n + 2) :
    (b + (2 * n + 2) - a) % (2 * n + 2) = n + 2 ↔ (a + (2 * n + 2) - b) % (2 * n + 2) = n := by
  rw [mod_iff _ _ _ (by omega) (by omega), mod_iff _ _ _ (by omega) (by omega)]
  omega

lemma gameB_eq (n : ℕ) (hn : 1 ≤ n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ) :
    tr (gameB n G) = fun r c => Mg n (fun j i => G (Sum.inr j) (Sum.inl i)) n r c := by
  funext r c
  unfold tr gameB Mg
  have hi := idx_lt r; have hj := idx_lt c
  have key := (int_cond (idx n c.val) (idx n r.val) (2 * n + 2) (n + 2) hj (by omega)).trans
    (cond_swap (idx n c.val) (idx n r.val) n hn hj hi)
  push_cast at key
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | rfl
    | (exfalso; omega)
    | (exfalso; first | exact ‹¬ _› (key.1 ‹_›) | exact ‹¬ _› (key.2 ‹_›))


lemma card_sub {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) [DecidablePred P]
    (Q : β → Prop) [DecidablePred Q] (f : α → β) (hf : Function.Injective f)
    (h : ∀ a, P a → Q (f a)) : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card_of_injOn f (by intro a ha; simp only [Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_setOf_eq] at ha ⊢; exact h a ha) hf.injOn

theorem main (n : ℕ) (hn : 1 ≤ n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) :
    IsReBimatrixGame (Thm2.gameA n G) (Thm2.gameB n G) := by
  obtain ⟨hv, hd, -, hout, hin⟩ := hG
  refine ⟨?_, ?_⟩
  · rw [gameA_eq]
    exact Mg_side _ (n + 1) (fun i j s t => hv _ _ (by simp) s t) (fun i j => hd _ _ (by simp))
      (fun i => (card_sub _ _ Sum.inr Sum.inr_injective (fun j hj => ⟨by simp, hj⟩)).trans
        (hout (Sum.inl i)))
      (fun j => (card_sub _ _ Sum.inl Sum.inl_injective (fun i hi => ⟨by simp, hi⟩)).trans
        (hin (Sum.inr j))) (by omega) le_rfl
  · rw [gameB_eq n hn]
    exact Mg_side _ n (fun j i s t => hv _ _ (by simp) s t) (fun j i => hd _ _ (by simp))
      (fun j => (card_sub _ _ Sum.inl Sum.inl_injective (fun i hi => ⟨by simp, hi⟩)).trans
        (hout (Sum.inr j)))
      (fun i => (card_sub _ _ Sum.inr Sum.inr_injective (fun j hj => ⟨by simp, hj⟩)).trans
        (hin (Sum.inl i))) le_rfl (by omega)

end SparseWinLose.ClassPf

theorem solution (n : ℕ) (hn : 1 ≤ n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : SparseWinLose.IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0) :
    SparseWinLose.IsReBimatrixGame (SparseWinLose.Thm2.gameA n G) (SparseWinLose.Thm2.gameB n G) :=
  SparseWinLose.ClassPf.main n hn G hG
