-- Prove2me | solution 1 for ReplParity.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T09:57:31.976387+00:00
-- url     : https://prove2.me/submissions/703149b9-2168-40ef-b107-af7249135abe

import Mathlib
import Definitions.hex_fb.hex_85.Def_ReplParity_mult

namespace RPAux
open ReplParity
open Classical

variable {n : ℕ}

/-! ### Unfolding `passAux` -/

lemma passAux_nil (K : List (Vec n)) : passAux K [] = (K, []) := by
  rw [passAux]

lemma passAux_cons_pos {K vs : List (Vec n)} {w : Vec n} (h : w ∈ spanOf K) :
    passAux K (w :: vs) = ((passAux K vs).1, w :: (passAux K vs).2) := by
  rw [passAux]
  exact if_pos h

lemma passAux_cons_neg {K vs : List (Vec n)} {w : Vec n} (h : w ∉ spanOf K) :
    passAux K (w :: vs) = passAux (K ++ [w]) vs := by
  rw [passAux]
  exact if_neg h

lemma setOf_append (K : List (Vec n)) (w : Vec n) :
    {x | x ∈ K ++ [w]} = insert w {x | x ∈ K} := by
  ext x
  simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff]
  tauto

lemma spanOf_append_singleton (K : List (Vec n)) (w : Vec n) :
    spanOf (K ++ [w]) = Submodule.span (ZMod 2) (insert w {x | x ∈ K}) := by
  show Submodule.span (ZMod 2) {x | x ∈ K ++ [w]} = _
  rw [setOf_append]

/-! ### Basic facts on one pass -/

lemma passAux_prefix : ∀ (vs K : List (Vec n)), ∃ A, (passAux K vs).1 = K ++ A := by
  intro vs
  induction vs with
  | nil =>
    intro K
    exact ⟨[], by rw [passAux_nil, List.append_nil]⟩
  | cons w vs ih =>
    intro K
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h]
      exact ih K
    · rw [passAux_cons_neg h]
      obtain ⟨A, hA⟩ := ih (K ++ [w])
      exact ⟨[w] ++ A, by rw [hA, List.append_assoc]⟩

lemma kept_ne_nil (vs K : List (Vec n)) (w : Vec n) : (passAux (K ++ [w]) vs).1 ≠ [] := by
  obtain ⟨A, hA⟩ := passAux_prefix vs (K ++ [w])
  rw [hA]
  simp

lemma rest_sublist : ∀ (vs K : List (Vec n)), (passAux K vs).2.Sublist vs := by
  intro vs
  induction vs with
  | nil =>
    intro K
    rw [passAux_nil]
  | cons w vs ih =>
    intro K
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h]
      exact List.Sublist.cons_cons w (ih K)
    · rw [passAux_cons_neg h]
      exact List.Sublist.cons w (ih (K ++ [w]))

lemma rest_mem_span : ∀ (vs K : List (Vec n)), ∀ x ∈ (passAux K vs).2,
    x ∈ spanOf (passAux K vs).1 := by
  intro vs
  induction vs with
  | nil =>
    intro K x hx
    rw [passAux_nil] at hx
    simp at hx
  | cons w vs ih =>
    intro K x hx
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h] at hx ⊢
      rcases List.mem_cons.mp hx with hxw | hx'
      · obtain ⟨A, hA⟩ := passAux_prefix vs K
        show x ∈ spanOf (passAux K vs).1
        rw [hA, hxw]
        exact Submodule.span_mono (fun y hy => List.mem_append_left _ hy) h
      · exact ih K x hx'
    · rw [passAux_cons_neg h] at hx ⊢
      exact ih (K ++ [w]) x hx

lemma kept_mem : ∀ (vs K : List (Vec n)), ∀ x ∈ (passAux K vs).1, x ∈ K ∨ x ∈ vs := by
  intro vs
  induction vs with
  | nil =>
    intro K x hx
    rw [passAux_nil] at hx
    exact Or.inl hx
  | cons w vs ih =>
    intro K x hx
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h] at hx
      rcases ih K x hx with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons.mpr (Or.inr h1))
    · rw [passAux_cons_neg h] at hx
      rcases ih (K ++ [w]) x hx with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h2)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h1))

lemma kept_ne_zero : ∀ (vs K : List (Vec n)), ∀ x ∈ (passAux K vs).1, x ∈ K ∨ x ≠ 0 := by
  intro vs
  induction vs with
  | nil =>
    intro K x hx
    rw [passAux_nil] at hx
    exact Or.inl hx
  | cons w vs ih =>
    intro K x hx
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h] at hx
      exact ih K x hx
    · rw [passAux_cons_neg h] at hx
      rcases ih (K ++ [w]) x hx with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl h2
        · right
          rw [List.mem_singleton.mp h2]
          intro h0
          apply h
          rw [h0]
          exact Submodule.zero_mem _
      · exact Or.inr h1

lemma pass_length : ∀ (vs K : List (Vec n)),
    (passAux K vs).1.length + (passAux K vs).2.length = K.length + vs.length := by
  intro vs
  induction vs with
  | nil =>
    intro K
    rw [passAux_nil]
  | cons w vs ih =>
    intro K
    by_cases h : w ∈ spanOf K
    · rw [passAux_cons_pos h]
      have := ih K
      show (passAux K vs).1.length + ((passAux K vs).2.length + 1) = K.length + (vs.length + 1)
      omega
    · rw [passAux_cons_neg h]
      have := ih (K ++ [w])
      rw [List.length_append, List.length_singleton] at this
      rw [List.length_cons]
      omega

/-! ### Passes with different accumulators -/

lemma same_pass : ∀ (vs K₁ K₂ : List (Vec n)), spanOf K₁ = spanOf K₂ →
    (passAux K₁ vs).2 = (passAux K₂ vs).2 ∧
      spanOf (passAux K₁ vs).1 = spanOf (passAux K₂ vs).1 := by
  intro vs
  induction vs with
  | nil =>
    intro K₁ K₂ hK
    rw [passAux_nil, passAux_nil]
    exact ⟨rfl, hK⟩
  | cons w vs ih =>
    intro K₁ K₂ hK
    by_cases h : w ∈ spanOf K₁
    · have h2 : w ∈ spanOf K₂ := hK ▸ h
      rw [passAux_cons_pos h, passAux_cons_pos h2]
      obtain ⟨i1, i2⟩ := ih K₁ K₂ hK
      exact ⟨congrArg (fun t => w :: t) i1, i2⟩
    · have h2 : w ∉ spanOf K₂ := hK ▸ h
      rw [passAux_cons_neg h, passAux_cons_neg h2]
      apply ih
      rw [spanOf_append_singleton, spanOf_append_singleton, Submodule.span_insert,
        Submodule.span_insert]
      rw [show Submodule.span (ZMod 2) {x | x ∈ K₁} = Submodule.span (ZMod 2) {x | x ∈ K₂} from hK]

lemma exA {S : Set (Vec n)} {v w : Vec n} (hw : w ∈ Submodule.span (ZMod 2) (insert v S))
    (hnot : w ∉ Submodule.span (ZMod 2) S) :
    Submodule.span (ZMod 2) (insert w S) = Submodule.span (ZMod 2) (insert v S) := by
  have hv : v ∈ Submodule.span (ZMod 2) (insert w S) :=
    mem_span_insert_exchange hw hnot
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]
      exact hw
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]
      exact hv
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)

/-- Exchange: if the second accumulator spans one more vector `v`, then either the first pass
finds a replacement (same final span, one rejected vector fewer) or the rejected lists agree. -/
lemma exch_pass (v : Vec n) : ∀ (vs K₁ K₂ : List (Vec n)), v ∉ spanOf K₁ →
    spanOf K₂ = Submodule.span (ZMod 2) (insert v {x | x ∈ K₁}) →
    (spanOf (passAux K₁ vs).1 = spanOf (passAux K₂ vs).1 ∧ (passAux K₁ vs).1 ≠ [] ∧
      ∃ i', i' < (passAux K₂ vs).2.length ∧
        (passAux K₁ vs).2 = (passAux K₂ vs).2.eraseIdx i') ∨
    (passAux K₁ vs).2 = (passAux K₂ vs).2 := by
  intro vs
  induction vs with
  | nil =>
    intro K₁ K₂ _ _
    rw [passAux_nil, passAux_nil]
    exact Or.inr rfl
  | cons w vs ih =>
    intro K₁ K₂ hv hK
    have hle : spanOf K₁ ≤ spanOf K₂ := by
      rw [hK]
      exact Submodule.span_mono (Set.subset_insert _ _)
    by_cases h1 : w ∈ spanOf K₁
    · have h2 : w ∈ spanOf K₂ := hle h1
      rw [passAux_cons_pos h1, passAux_cons_pos h2]
      rcases ih K₁ K₂ hv hK with ⟨a, b, i', c, e⟩ | a
      · exact Or.inl ⟨a, b, i' + 1, Nat.succ_lt_succ c, congrArg (fun t => w :: t) e⟩
      · exact Or.inr (congrArg (fun t => w :: t) a)
    · by_cases h2 : w ∈ spanOf K₂
      · rw [passAux_cons_neg h1, passAux_cons_pos h2]
        have hsp : spanOf (K₁ ++ [w]) = spanOf K₂ := by
          rw [spanOf_append_singleton, hK]
          exact exA (hK ▸ h2) h1
        obtain ⟨hr, hk⟩ := same_pass vs (K₁ ++ [w]) K₂ hsp
        exact Or.inl ⟨hk, kept_ne_nil vs K₁ w, 0, Nat.succ_pos _, hr⟩
      · rw [passAux_cons_neg h1, passAux_cons_neg h2]
        apply ih
        · rw [spanOf_append_singleton]
          intro hmem
          exact h2 (hK ▸ mem_span_insert_exchange hmem hv)
        · calc spanOf (K₂ ++ [w])
              = Submodule.span (ZMod 2) {w} ⊔ Submodule.span (ZMod 2) {x | x ∈ K₂} := by
                rw [spanOf_append_singleton, Submodule.span_insert]
            _ = Submodule.span (ZMod 2) {w} ⊔
                (Submodule.span (ZMod 2) {v} ⊔ Submodule.span (ZMod 2) {x | x ∈ K₁}) := by
                rw [show Submodule.span (ZMod 2) {x | x ∈ K₂} =
                  Submodule.span (ZMod 2) (insert v {x | x ∈ K₁}) from hK, Submodule.span_insert]
            _ = Submodule.span (ZMod 2) {v} ⊔
                (Submodule.span (ZMod 2) {w} ⊔ Submodule.span (ZMod 2) {x | x ∈ K₁}) :=
                sup_left_comm _ _ _
            _ = Submodule.span (ZMod 2) (insert v (insert w {x | x ∈ K₁})) := by
                rw [Submodule.span_insert, Submodule.span_insert]
            _ = Submodule.span (ZMod 2) (insert v {x | x ∈ K₁ ++ [w]}) := by
                rw [setOf_append]

/-- Effect of deleting one input vector on a single pass. -/
lemma del_pass : ∀ (vs K : List (Vec n)) (i : ℕ), i < vs.length →
    (spanOf (passAux K (vs.eraseIdx i)).1 = spanOf (passAux K vs).1 ∧
      ((passAux K (vs.eraseIdx i)).1 = [] ↔ (passAux K vs).1 = []) ∧
      ∃ i', i' < (passAux K vs).2.length ∧
        (passAux K (vs.eraseIdx i)).2 = (passAux K vs).2.eraseIdx i') ∨
    ((passAux K vs).1 ≠ [] ∧ (passAux K (vs.eraseIdx i)).2 = (passAux K vs).2) := by
  intro vs
  induction vs with
  | nil =>
    intro K i hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons w vs ih =>
    intro K i hi
    cases i with
    | zero =>
      rw [List.eraseIdx_cons_zero]
      by_cases h : w ∈ spanOf K
      · rw [passAux_cons_pos h]
        exact Or.inl ⟨rfl, Iff.rfl, 0, Nat.succ_pos _, rfl⟩
      · rw [passAux_cons_neg h]
        have hne := kept_ne_nil vs K w
        rcases exch_pass w vs K (K ++ [w]) h (spanOf_append_singleton K w) with
          ⟨a, b, i', c, e⟩ | a
        · exact Or.inl ⟨a, ⟨fun hh => absurd hh b, fun hh => absurd hh hne⟩, i', c, e⟩
        · exact Or.inr ⟨hne, a⟩
    | succ j =>
      rw [List.eraseIdx_cons_succ]
      have hj : j < vs.length := Nat.lt_of_succ_lt_succ hi
      by_cases h : w ∈ spanOf K
      · rw [passAux_cons_pos h, passAux_cons_pos h]
        rcases ih K j hj with ⟨a, b, i', c, e⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a, b, i' + 1, Nat.succ_lt_succ c, congrArg (fun t => w :: t) e⟩
        · exact Or.inr ⟨a, congrArg (fun t => w :: t) b⟩
      · rw [passAux_cons_neg h, passAux_cons_neg h]
        exact ih (K ++ [w]) j hj

/-! ### The partition -/

lemma greedy_nil : (greedyPass ([] : List (Vec n))).1 = [] := by
  show (passAux [] ([] : List (Vec n))).1 = []
  rw [passAux_nil]

lemma greedy_length_lt (l : List (Vec n)) (hk : (greedyPass l).1 ≠ []) :
    (greedyPass l).2.length < l.length := by
  have hk' : (passAux [] l).1 ≠ [] := hk
  have h := pass_length l []
  rw [List.length_nil, Nat.zero_add] at h
  have hpos : 0 < (passAux [] l).1.length :=
    Nat.pos_of_ne_zero (fun h0 => hk' (List.eq_nil_of_length_eq_zero h0))
  show (passAux [] l).2.length < l.length
  omega

lemma greedy_nil_rest (l : List (Vec n)) (hk : (greedyPass l).1 = []) : (greedyPass l).2 = l := by
  have hk' : (passAux [] l).1 = [] := hk
  have h := pass_length l []
  rw [hk', List.length_nil, Nat.zero_add, Nat.zero_add] at h
  exact (rest_sublist l []).eq_of_length h

lemma pf_zero (l : List (Vec n)) : partitionFuel 0 l = [] := by
  rw [partitionFuel]

lemma pf_succ_nil {l : List (Vec n)} (k : ℕ) (h : (greedyPass l).1 = []) :
    partitionFuel (k + 1) l = [] := by
  rw [partitionFuel]
  exact if_pos h

lemma pf_succ_cons {l : List (Vec n)} (k : ℕ) (h : (greedyPass l).1 ≠ []) :
    partitionFuel (k + 1) l = (greedyPass l).1 :: partitionFuel k (greedyPass l).2 := by
  rw [partitionFuel]
  exact if_neg h

lemma fuel_irrel : ∀ (k k' : ℕ) (l : List (Vec n)), l.length ≤ k → l.length ≤ k' →
    partitionFuel k l = partitionFuel k' l := by
  intro k
  induction k with
  | zero =>
    intro k' l h _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst hl
    cases k' with
    | zero => rfl
    | succ k' => rw [pf_zero, pf_succ_nil k' greedy_nil]
  | succ k ih =>
    intro k' l h h'
    cases k' with
    | zero =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h')
      subst hl
      rw [pf_zero, pf_succ_nil k greedy_nil]
    | succ k' =>
      by_cases hk : (greedyPass l).1 = []
      · rw [pf_succ_nil k hk, pf_succ_nil k' hk]
      · have hlt := greedy_length_lt l hk
        rw [pf_succ_cons k hk, pf_succ_cons k' hk,
          ih k' (greedyPass l).2 (by omega) (by omega)]

/-- The partition with exactly enough fuel. -/
noncomputable def pt (l : List (Vec n)) : List (List (Vec n)) := partitionFuel l.length l

lemma pt_nil {l : List (Vec n)} (hk : (greedyPass l).1 = []) : pt l = [] := by
  cases l with
  | nil => exact pf_zero _
  | cons a t => exact pf_succ_nil t.length hk

lemma pt_cons {l : List (Vec n)} (hk : (greedyPass l).1 ≠ []) :
    pt l = (greedyPass l).1 :: pt (greedyPass l).2 := by
  cases l with
  | nil => exact absurd greedy_nil hk
  | cons a t =>
    have hlt := greedy_length_lt (a :: t) hk
    rw [List.length_cons] at hlt
    show partitionFuel (t.length + 1) (a :: t) = _
    rw [pf_succ_cons t.length hk]
    congr 1
    exact fuel_irrel _ _ _ (by omega) le_rfl

/-- Chain property, containment and non-triviality of the spans. -/
lemma chainInv : ∀ (m : ℕ) (l : List (Vec n)), l.length ≤ m →
    ((pt l).map spanOf).Pairwise (fun V W => W ≤ V) ∧ (∀ P ∈ pt l, spanOf P ≤ spanOf l) ∧
      (∀ P ∈ pt l, spanOf P ≠ ⊥) := by
  intro m
  induction m with
  | zero =>
    intro l hl
    by_cases hk : (greedyPass l).1 = []
    · rw [pt_nil hk]
      simp
    · have := greedy_length_lt l hk
      omega
  | succ m ih =>
    intro l hl
    by_cases hk : (greedyPass l).1 = []
    · rw [pt_nil hk]
      simp
    · rw [pt_cons hk]
      have hlen := greedy_length_lt l hk
      obtain ⟨h1, h2, h3⟩ := ih (greedyPass l).2 (by omega)
      have hrk : spanOf (greedyPass l).2 ≤ spanOf (greedyPass l).1 :=
        Submodule.span_le.mpr (fun x hx => rest_mem_span l [] x hx)
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun W hW => ?_, h1⟩
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hW
        exact (h2 P hP).trans hrk
      · intro P hP
        rcases List.mem_cons.mp hP with hPk | hP'
        · rw [hPk]
          refine Submodule.span_mono (fun x hx => ?_)
          rcases kept_mem l [] x hx with h4 | h4
          · simp at h4
          · exact h4
        · exact (h2 P hP').trans
            (Submodule.span_mono (fun x hx => (rest_sublist l []).subset hx))
      · intro P hP
        rcases List.mem_cons.mp hP with hPk | hP'
        · rw [hPk]
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hk
          intro hbot
          have hx0 : x ≠ 0 := by
            rcases kept_ne_zero l [] x hx with h4 | h4
            · simp at h4
            · exact h4
          have hxs : x ∈ spanOf (greedyPass l).1 := Submodule.subset_span hx
          rw [hbot] at hxs
          exact hx0 ((Submodule.mem_bot _).mp hxs)
        · exact h3 P hP'

lemma card_le (l : List (Vec n)) : ((pt l).map spanOf).toFinset.card ≤ n := by
  obtain ⟨h1, _, h3⟩ := chainInv l.length l le_rfl
  haveI : Std.Symm (fun V W : Subsp n => W ≤ V ∨ V ≤ W) := ⟨fun _ _ h => h.symm⟩
  have hpw : ((pt l).map spanOf).Pairwise (fun V W : Subsp n => W ≤ V ∨ V ≤ W) :=
    h1.imp (fun h => Or.inl h)
  have hcomp : ∀ V ∈ (pt l).map spanOf, ∀ W ∈ (pt l).map spanOf, W ≤ V ∨ V ≤ W :=
    fun V hV W hW => List.Pairwise.forall_of_forall (R := fun V W : Subsp n => W ≤ V ∨ V ≤ W)
      (fun V _ => Or.inl le_rfl) hpw hV hW
  have hcard : ((pt l).map spanOf).toFinset.card ≤ (Finset.Icc 1 n).card := by
    apply Finset.card_le_card_of_injOn (fun V : Subsp n => Module.finrank (ZMod 2) V)
    · intro V hV
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hV))
      have hup : Module.finrank (ZMod 2) (spanOf P) ≤ n :=
        (Submodule.finrank_le (spanOf P)).trans_eq (Module.finrank_fin_fun (ZMod 2))
      have hlo : 0 < Module.finrank (ZMod 2) (spanOf P) :=
        Nat.pos_of_ne_zero (fun h0 => h3 P hP (Submodule.finrank_eq_zero.mp h0))
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hup⟩)
    · intro V hV W hW hVW
      have hV' := List.mem_toFinset.mp (Finset.mem_coe.mp hV)
      have hW' := List.mem_toFinset.mp (Finset.mem_coe.mp hW)
      rcases hcomp V hV' W hW' with h | h
      · exact (Submodule.eq_of_le_of_finrank_eq h hVW.symm).symm
      · exact Submodule.eq_of_le_of_finrank_eq h hVW
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact hcard

/-! ### Deletion -/

/-- `A'` is obtained from `A` by doing nothing, removing one entry, or replacing one entry. -/
def Rel (A A' : List (Subsp n)) : Prop :=
  A' = A ∨ ∃ pre post V, A = pre ++ V :: post ∧ (A' = pre ++ post ∨ ∃ V', A' = pre ++ V' :: post)

lemma Rel_cons (V : Subsp n) {A A' : List (Subsp n)} (h : Rel A A') : Rel (V :: A) (V :: A') := by
  rcases h with h | ⟨pre, post, V₀, hA, h⟩
  · subst h
    exact Or.inl rfl
  · subst hA
    rcases h with h | ⟨V', h⟩
    · subst h
      exact Or.inr ⟨V :: pre, post, V₀, rfl, Or.inl rfl⟩
    · subst h
      exact Or.inr ⟨V :: pre, post, V₀, rfl, Or.inr ⟨V', rfl⟩⟩

lemma delRel : ∀ (m : ℕ) (l : List (Vec n)) (i : ℕ), l.length ≤ m → i < l.length →
    Rel ((pt l).map spanOf) ((pt (l.eraseIdx i)).map spanOf) := by
  intro m
  induction m with
  | zero =>
    intro l i hl hi
    omega
  | succ m ih =>
    intro l i hl hi
    rcases del_pass l [] i hi with ⟨h1, h2, i', h3, h4⟩ | ⟨h1, h2⟩
    · by_cases hk : (greedyPass l).1 = []
      · have hk' : (greedyPass (l.eraseIdx i)).1 = [] := h2.mpr hk
        rw [pt_nil hk, pt_nil hk']
        exact Or.inl rfl
      · have hk' : (greedyPass (l.eraseIdx i)).1 ≠ [] := fun h => hk (h2.mp h)
        have hr : (greedyPass (l.eraseIdx i)).2 = (greedyPass l).2.eraseIdx i' := h4
        have hs : spanOf (greedyPass (l.eraseIdx i)).1 = spanOf (greedyPass l).1 := h1
        have hlt := greedy_length_lt l hk
        rw [pt_cons hk, pt_cons hk', List.map_cons, List.map_cons, hr, hs]
        exact Rel_cons _ (ih _ i' (by omega) h3)
    · have hk : (greedyPass l).1 ≠ [] := h1
      have hr : (greedyPass (l.eraseIdx i)).2 = (greedyPass l).2 := h2
      rw [pt_cons hk, List.map_cons]
      by_cases hk' : (greedyPass (l.eraseIdx i)).1 = []
      · have h5 : pt (greedyPass l).2 = [] := by
          rw [← hr, greedy_nil_rest _ hk']
          exact pt_nil hk'
        rw [pt_nil hk', h5]
        exact Or.inr ⟨[], [], _, rfl, Or.inl rfl⟩
      · rw [pt_cons hk', List.map_cons, hr]
        exact Or.inr ⟨[], _, _, rfl, Or.inr ⟨_, rfl⟩⟩

/-! ### Counting -/

noncomputable def cnt (A : List (Subsp n)) (V : Subsp n) : ℤ :=
  ((A.filter (fun W => W = V)).length : ℤ)

lemma cnt_append (A B : List (Subsp n)) (V : Subsp n) : cnt (A ++ B) V = cnt A V + cnt B V := by
  simp [cnt, List.filter_append]

lemma cnt_cons (W : Subsp n) (A : List (Subsp n)) (V : Subsp n) :
    cnt (W :: A) V = (if W = V then 1 else 0) + cnt A V := by
  by_cases h : W = V
  · simp [cnt, h]
    try ring
  · simp [cnt, h]

lemma sum_delta (V₀ : Subsp n) : ∑ V : Subsp n, (if V₀ = V then (1 : ℤ) else 0) = 1 := by
  simp

lemma cntLemma {A A' : List (Subsp n)} (h : Rel A A') :
    (∀ V, |cnt A V - cnt A' V| ≤ 1) ∧ ∑ V : Subsp n, |cnt A V - cnt A' V| ≤ 2 := by
  rcases h with h | ⟨pre, post, V₀, hA, h⟩
  · subst h
    simp
  · subst hA
    rcases h with h | ⟨V', h⟩
    · subst h
      have e : ∀ V, |cnt (pre ++ V₀ :: post) V - cnt (pre ++ post) V| =
          if V₀ = V then (1 : ℤ) else 0 := by
        intro V
        rw [cnt_append, cnt_cons, cnt_append]
        split_ifs <;> simp
      constructor
      · intro V
        rw [e]
        split_ifs <;> norm_num
      · rw [Finset.sum_congr rfl (fun V _ => e V), sum_delta]
        norm_num
    · subst h
      have e : ∀ V, |cnt (pre ++ V₀ :: post) V - cnt (pre ++ V' :: post) V| ≤
          (if V₀ = V then (1 : ℤ) else 0) + (if V' = V then (1 : ℤ) else 0) := by
        intro V
        rw [cnt_append, cnt_cons, cnt_append, cnt_cons]
        split_ifs <;> simp
      constructor
      · intro V
        rw [cnt_append, cnt_cons, cnt_append, cnt_cons]
        split_ifs <;> simp
      · calc ∑ V : Subsp n, |cnt (pre ++ V₀ :: post) V - cnt (pre ++ V' :: post) V|
            ≤ ∑ V : Subsp n, ((if V₀ = V then (1 : ℤ) else 0) + (if V' = V then (1 : ℤ) else 0)) :=
              Finset.sum_le_sum (fun V _ => e V)
          _ = 2 := by
              rw [Finset.sum_add_distrib, sum_delta, sum_delta]
              norm_num

lemma mult_eq (L : List (List (Vec n))) (V : Subsp n) :
    (((L.filter (fun P => spanOf P = V)).length : ℕ) : ℤ) = cnt (L.map spanOf) V := by
  unfold cnt
  rw [List.filter_map, List.length_map]
  rfl

end RPAux

open ReplParity

open Classical in
theorem solution (n : ℕ) (S : List (Vec n)) (hS : ∀ v ∈ S, v ≠ 0) :
    ((stablePartition S).map spanOf).Pairwise (fun V W => W ≤ V) ∧
    ((stablePartition S).map spanOf).toFinset.card ≤ n ∧
    ∀ i < S.length,
      (∀ V : Subsp n, |(mult S V : ℤ) - mult (S.eraseIdx i) V| ≤ 1) ∧
      ∑ V : Subsp n, |(mult S V : ℤ) - mult (S.eraseIdx i) V| ≤ 2 := by
  have hsp : stablePartition S = RPAux.pt S := by
    unfold stablePartition RPAux.pt
    rw [List.filter_eq_self.mpr]
    intro v hv
    exact decide_eq_true (hS v hv)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsp]
    exact (RPAux.chainInv S.length S le_rfl).1
  · rw [hsp]
    exact RPAux.card_le S
  · intro i hi
    have hsp' : stablePartition (S.eraseIdx i) = RPAux.pt (S.eraseIdx i) := by
      unfold stablePartition RPAux.pt
      rw [List.filter_eq_self.mpr]
      intro v hv
      exact decide_eq_true (hS v (List.mem_of_mem_eraseIdx hv))
    have hc := RPAux.cntLemma (RPAux.delRel S.length S i le_rfl hi)
    have hm : ∀ V : Subsp n, (mult S V : ℤ) = RPAux.cnt ((RPAux.pt S).map spanOf) V := by
      intro V
      unfold mult
      rw [hsp]
      exact RPAux.mult_eq _ V
    have hm' : ∀ V : Subsp n,
        (mult (S.eraseIdx i) V : ℤ) = RPAux.cnt ((RPAux.pt (S.eraseIdx i)).map spanOf) V := by
      intro V
      unfold mult
      rw [hsp']
      exact RPAux.mult_eq _ V
    simp only [hm, hm']
    exact hc
