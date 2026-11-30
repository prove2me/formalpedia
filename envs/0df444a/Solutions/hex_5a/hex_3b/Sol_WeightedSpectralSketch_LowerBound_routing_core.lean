-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.routing_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:59:44.98899+00:00
-- url     : https://prove2.me/submissions/443efdab-448b-4cef-a77c-543050c93986

import Mathlib
import Definitions.hex_ff.hex_ea.Def_WeightedSpectralSketch_LowerBound_Ring
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve

namespace WeightedSpectralSketch.LowerBound.RTEAux

open Classical

variable {ℓ : ℕ}

def U (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) : Prop :=
  100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H i j).card ≤ ℓ - 1 ∧
    100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H j i).card ≤ ℓ - 1

def Ev [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) : Prop :=
  100 * (Finset.univ.filter fun i => ¬ U H i).card < ℓ ∧ U H 0 ∧ U H (halfBlock ℓ)

def Valid [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (l : List (Fin ℓ)) : Prop :=
  l.head? = some 0 ∧ l.getLast? = some (halfBlock ℓ) ∧
    l.IsChain (fun a c => a < c ∧ H a c) ∧ ∀ x ∈ l, U H x

lemma valid_length_le [NeZero ℓ] {H : Fin ℓ → Fin ℓ → Prop} {l : List (Fin ℓ)}
    (h : Valid H l) : l.length ≤ ℓ := by
  have hc : l.IsChain (· < ·) := h.2.2.1.imp (fun _ _ h => h.1)
  have hp : l.Pairwise (· < ·) := List.isChain_iff_pairwise.1 hc
  have hn : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have := hn.length_le_card
  simpa using this

lemma exists_max [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (h : ∃ l, Valid H l) :
    ∃ l, Valid H l ∧ ∀ l', Valid H l' → l'.length ≤ l.length := by
  obtain ⟨l0, hl0⟩ := h
  let P : ℕ → Prop := fun k => ∃ l, Valid H l ∧ l.length = k
  have hP : P (Nat.findGreatest P ℓ) :=
    Nat.findGreatest_spec (P := P) (valid_length_le hl0) ⟨l0, hl0, rfl⟩
  obtain ⟨l, hl, hlen⟩ := hP
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (valid_length_le hl') ⟨l', hl', rfl⟩

noncomputable def path [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) : List (Fin ℓ) :=
  if h : ∃ l, Valid H l then (exists_max H h).choose else []

lemma path_spec [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (h : ∃ l, Valid H l) :
    Valid H (path H) ∧ ∀ l', Valid H l' → l'.length ≤ (path H).length := by
  unfold path
  rw [dif_pos h]
  exact (exists_max H h).choose_spec

lemma mem_zip_tail {α : Type*} {x y : α} : ∀ {l : List α}, (x, y) ∈ l.zip l.tail →
    ∃ l₁ l₂, l = l₁ ++ x :: y :: l₂
  | [], h => by simp at h
  | [a], h => by simp at h
  | a :: b :: l, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨[], l, rfl⟩
    · obtain ⟨l₁, l₂, e⟩ := mem_zip_tail (l := b :: l) (by simpa using h)
      exact ⟨a :: l₁, l₂, by rw [e]; rfl⟩

lemma zip_tail_nodup {l : List (Fin ℓ)} (hp : l.Pairwise (· < ·)) : (l.zip l.tail).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      refine ⟨?_, ih hp.of_cons⟩
      intro hm
      have := (List.of_mem_zip hm).1
      have hlt := List.rel_of_pairwise_cons hp this
      exact lt_irrefl _ hlt

/-- insertion fails for maximal paths -/
def Z [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (p : Fin ℓ × Fin ℓ) : Prop :=
  U H p.1 ∧ U H p.2 ∧ H p.1 p.2 ∧ ∀ k, p.1 < k → k < p.2 → ¬ (U H k ∧ H p.1 k ∧ H k p.2)

lemma path_pairs [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (h : ∃ l, Valid H l)
    (p : Fin ℓ × Fin ℓ) (hp : p ∈ (path H).zip (path H).tail) :
    p.1 < p.2 ∧ p.2 ≤ halfBlock ℓ ∧ Z H p := by
  obtain ⟨hv, hmax⟩ := path_spec H h
  set l := path H with hl
  obtain ⟨x, y⟩ := p
  obtain ⟨l₁, l₂, e⟩ := mem_zip_tail hp
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hch : (l₁ ++ x :: y :: l₂).IsChain (fun a c => a < c ∧ H a c) := e ▸ h3
  have hxy : x < y ∧ H x y := by
    have := (List.isChain_append.1 hch).2.1
    exact (List.isChain_cons_cons.1 this).1
  have hpw : l.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 (h3.imp (fun _ _ h => h.1))
  have hyl : y ∈ l := by rw [e]; simp
  have hyh : y ≤ halfBlock ℓ := by
    -- every element is ≤ the last element
    have hlast : l.getLast? = some (halfBlock ℓ) := h2
    have hne : l ≠ [] := by intro h0; rw [h0] at hyl; simp at hyl
    have hgl : l.getLast hne = halfBlock ℓ := by
      rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
    rw [← hgl]
    have hl2 := List.dropLast_append_getLast hne
    have hz := hyl
    have hpw' := hpw
    rw [← hl2] at hz hpw'
    rw [List.pairwise_append] at hpw'
    rcases List.mem_append.1 hz with hz | hz
    · exact le_of_lt (hpw'.2.2 y hz _ (by simp))
    · simp at hz; exact le_of_eq hz
  refine ⟨hxy.1, hyh, h4 x (by rw [e]; simp), h4 y hyl, hxy.2, ?_⟩
  intro k hxk hky ⟨hUk, hxk', hky'⟩
  let l' := l₁ ++ x :: k :: y :: l₂
  have hv' : Valid H l' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h1, e]; cases l₁ <;> rfl
    · rw [← h2, e]
      show (l₁ ++ x :: k :: y :: l₂).getLast? = _
      have e1 : l₁ ++ x :: k :: y :: l₂ = (l₁ ++ [x, k]) ++ (y :: l₂) := by simp
      have e2 : l₁ ++ x :: y :: l₂ = (l₁ ++ [x]) ++ (y :: l₂) := by simp
      obtain ⟨z, hz⟩ : ∃ z, (y :: l₂).getLast? = some z :=
        ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      rw [e1, e2, List.getLast?_append (l := l₁ ++ [x, k]), List.getLast?_append (l := l₁ ++ [x]), hz]
      rfl
    · obtain ⟨c1, c2, c3⟩ := List.isChain_append.1 hch
      refine List.isChain_append.2 ⟨c1, ?_, ?_⟩
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨⟨hxk, hxk'⟩, ⟨hky, hky'⟩, (List.isChain_cons_cons.1 c2).2⟩
      · simpa using c3
    · intro z hz
      simp only [l', List.mem_append, List.mem_cons] at hz
      rcases hz with hz | hz | hz | hz | hz
      · exact h4 z (by rw [e]; simp [hz])
      · exact h4 z (by rw [e]; simp [hz])
      · rw [hz]; exact hUk
      · exact h4 z (by rw [e]; simp [hz])
      · exact h4 z (by rw [e]; simp [hz])
  have := hmax l' hv'
  have hlen : l'.length = l.length + 1 := by rw [e]; simp [l']; omega
  omega

def Pairs [NeZero ℓ] : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.2 ≤ halfBlock ℓ

lemma cost_le [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) (h : ∃ l, Valid H l) :
    pathCost ℓ (path H) ≤
      ∑ p ∈ (Pairs : Finset (Fin ℓ × Fin ℓ)), if Z H p then cycDist ℓ p.2 p.1 ^ 8 else 0 := by
  obtain ⟨hv, _⟩ := path_spec H h
  have hpw : (path H).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 (hv.2.2.1.imp (fun _ _ h => h.1))
  have hnd := zip_tail_nodup hpw
  unfold pathCost
  rw [← List.sum_toFinset _ hnd, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨h1, h2, h3⟩ := path_pairs H h p hp
    simp [Pairs, h1, h2, h3]
  · intros; exact Nat.zero_le _

lemma half_val [NeZero ℓ] (hℓ : 2 ≤ ℓ) : ((halfBlock ℓ : Fin ℓ) : ℕ) = ℓ / 2 := by
  unfold halfBlock
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.div_lt_self (by omega) (by norm_num))

lemma exists_valid [NeZero ℓ] (hℓ : 10 ≤ ℓ) (H : Fin ℓ → Fin ℓ → Prop) (hE : Ev H) :
    ∃ l, Valid H l := by
  obtain ⟨hcnt, hU0, hUh⟩ := hE
  have hh := half_val (ℓ := ℓ) (by omega)
  set X : Finset (Fin ℓ) := (Finset.univ.filter fun k => ¬ U H k) ∪
    (Finset.univ.filter fun j => j ≠ 0 ∧ ¬ H 0 j) ∪
    (Finset.univ.filter fun j => j ≠ halfBlock ℓ ∧ ¬ H j (halfBlock ℓ)) with hX
  have hXc : 100 * X.card < 3 * ℓ - 2 := by
    have h1 : X.card ≤ ((Finset.univ.filter fun k => ¬ U H k) ∪
      (Finset.univ.filter fun j => j ≠ 0 ∧ ¬ H 0 j)).card +
      (Finset.univ.filter fun j => j ≠ halfBlock ℓ ∧ ¬ H j (halfBlock ℓ)).card :=
      Finset.card_union_le _ _
    have h2 := Finset.card_union_le (Finset.univ.filter fun k => ¬ U H k)
      (Finset.univ.filter fun j => j ≠ 0 ∧ ¬ H 0 j)
    have h3 := hU0.1
    have h4 := hUh.2
    omega
  set Y : Finset (Fin ℓ) := Finset.univ.filter fun k : Fin ℓ => 0 < (k : ℕ) ∧ (k : ℕ) < ℓ / 2
  have hYc : ℓ / 2 - 1 ≤ Y.card := by
    have : (Finset.Ioo 0 (ℓ / 2)).card ≤ Y.card := by
      apply Finset.card_le_card_of_injOn (fun k => (⟨k % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ))
      · intro k hk
        simp only [Finset.coe_Ioo, Set.mem_Ioo] at hk
        simp only [Y, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; exact hk
      · intro a ha b hb hab
        simp only [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
        have := congrArg Fin.val hab
        simp only at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    simpa using this
  have hne : ¬ Y ⊆ X := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨k, hkY, hkX⟩ := Finset.not_subset.1 hne
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hkY
  simp only [hX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_and, not_not] at hkX
  obtain ⟨⟨hUk, hk0⟩, hkh⟩ := hkX
  have hk0' : k ≠ 0 := by intro e; rw [e] at hkY; simp at hkY
  have hkh' : k ≠ halfBlock ℓ := by intro e; rw [e, hh] at hkY; omega
  refine ⟨[0, k, halfBlock ℓ], rfl, rfl, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨⟨?_, hk0 hk0'⟩, ⟨?_, hkh hkh'⟩⟩
    · rw [Fin.lt_def]; simpa using hkY.1
    · rw [Fin.lt_def, hh]; exact hkY.2
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hU0
    · exact hUk
    · exact hUh

lemma card_filter_equiv {α : Type*} [Fintype α] (e : α ≃ α) (P : α → Prop)
    {_ : DecidablePred P} {_ : DecidablePred fun x => P (e x)} :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

lemma U_comp (G : Fin ℓ → Fin ℓ → Prop) (ρ : Equiv.Perm (Fin ℓ)) (a : Fin ℓ) :
    U (fun x c => G (ρ x) (ρ c)) a ↔ U G (ρ a) := by
  unfold U
  have e1 : (Finset.univ.filter fun j => j ≠ a ∧ ¬ G (ρ a) (ρ j)) =
      Finset.univ.filter (fun j => ρ j ≠ ρ a ∧ ¬ G (ρ a) (ρ j)) := by
    ext j; simp [ρ.injective.ne_iff]
  have e2 : (Finset.univ.filter fun j => j ≠ a ∧ ¬ G (ρ j) (ρ a)) =
      Finset.univ.filter (fun j => ρ j ≠ ρ a ∧ ¬ G (ρ j) (ρ a)) := by
    ext j; simp [ρ.injective.ne_iff]
  rw [e1, e2, card_filter_equiv ρ (fun j' => j' ≠ ρ a ∧ ¬ G (ρ a) j'),
    card_filter_equiv ρ (fun j' => j' ≠ ρ a ∧ ¬ G j' (ρ a))]

def Ev' (G : Fin ℓ → Fin ℓ → Prop) : Prop := 100 * (Finset.univ.filter fun i => ¬ U G i).card < ℓ

lemma Ev_comp [NeZero ℓ] (G : Fin ℓ → Fin ℓ → Prop) (ρ : Equiv.Perm (Fin ℓ)) :
    Ev (fun x c => G (ρ x) (ρ c)) ↔ Ev' G ∧ U G (ρ 0) ∧ U G (ρ (halfBlock ℓ)) := by
  unfold Ev Ev'
  rw [U_comp, U_comp]
  have e1 : (Finset.univ.filter fun i => ¬ U (fun x c => G (ρ x) (ρ c)) i) =
      Finset.univ.filter (fun i => ¬ U G (ρ i)) := by
    ext i; simp [U_comp]
  rw [e1, card_filter_equiv ρ (fun j => ¬ U G j)]

lemma count_bound (P0 : Finset (Fin ℓ)) (A : Equiv.Perm (Fin ℓ) → Prop)
    (W : Equiv.Perm (Fin ℓ) → Finset (Fin ℓ)) (w : ℕ)
    (hA : ∀ ρ a b, a ∉ P0 → b ∉ P0 → (A (ρ * Equiv.swap a b) ↔ A ρ))
    (hW : ∀ ρ a b, a ∉ P0 → b ∉ P0 → W (ρ * Equiv.swap a b) = W ρ)
    (hw : ∀ ρ, A ρ → (W ρ).card ≤ w) :
    ∀ I : Finset (Fin ℓ), Disjoint I P0 →
      (Finset.univ.filter fun ρ => A ρ ∧ ∀ k ∈ I, ρ k ∈ W ρ).card * (ℓ - P0.card) ^ I.card ≤
        w ^ I.card * (Finset.univ.filter A).card := by
  intro I
  induction I using Finset.induction_on with
  | empty => intro _; simp
  | insert a I' ha ih =>
    intro hd
    have hd' : Disjoint I' P0 := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd
    have haP : a ∉ P0 := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
    set m := ℓ - P0.card with hm
    set r := I'.card with hr
    set NI := (Finset.univ.filter fun ρ => A ρ ∧ ∀ k ∈ insert a I', ρ k ∈ W ρ).card with hNI
    set C : Equiv.Perm (Fin ℓ) → Prop := fun ρ => A ρ ∧ ∀ k ∈ I', ρ k ∈ W ρ with hC
    set NI' := (Finset.univ.filter C).card with hNI'
    have ih' := ih hd'
    rw [Finset.card_insert_of_notMem ha]
    set Q' : Finset (Fin ℓ) := (Finset.univ \ P0) \ I' with hQ'
    have hI'sub : I' ⊆ Finset.univ \ P0 := by
      intro k hk; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_left.1 hd' hk
    have hQc : Q'.card = m - r := by
      rw [hQ', Finset.card_sdiff_of_subset hI'sub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have haQ : a ∈ Q' := by simp [hQ', haP, ha]
    -- each b gives the same count
    have hSb : ∀ b ∈ Q', (Finset.univ.filter fun ρ => C ρ ∧ ρ b ∈ W ρ).card = NI := by
      intro b hb
      simp only [hQ', Finset.mem_sdiff, Finset.mem_univ, true_and] at hb
      have : (Finset.univ.filter fun ρ => C ρ ∧ ρ b ∈ W ρ) =
          Finset.univ.filter (fun ρ => A (ρ * Equiv.swap a b) ∧
            ∀ k ∈ insert a I', (ρ * Equiv.swap a b) k ∈ W (ρ * Equiv.swap a b)) := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hA ρ a b haP hb.1, hW ρ a b haP hb.1, Finset.forall_mem_insert, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left]
        have hk : ∀ k ∈ I', (ρ * Equiv.swap a b) k = ρ k := fun k hk => by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha hk)
            (by rintro rfl; exact hb.2 hk)]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, h3, fun k hk' => ?_⟩
          rw [hk k hk']; exact h2 k hk'
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, fun k hk' => ?_⟩, h2⟩
          have := h3 k hk'; rwa [hk k hk'] at this
      rw [this]
      exact card_filter_equiv (Equiv.mulRight (Equiv.swap a b))
        (fun ρ' => A ρ' ∧ ∀ k ∈ insert a I', ρ' k ∈ W ρ')
    have hsum : (m - r) * NI = ∑ b ∈ Q', (Finset.univ.filter fun ρ => C ρ ∧ ρ b ∈ W ρ).card := by
      rw [Finset.sum_congr rfl hSb, Finset.sum_const, smul_eq_mul, hQc]
    have hdc : ∑ b ∈ Q', (Finset.univ.filter fun ρ => C ρ ∧ ρ b ∈ W ρ).card =
        ∑ ρ ∈ Finset.univ.filter C, (Q'.filter fun b => ρ b ∈ W ρ).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Q') (t := Finset.univ.filter C) (r := fun b ρ => ρ b ∈ W ρ)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at this
      exact this
    have hinner : ∀ ρ ∈ Finset.univ.filter C, (Q'.filter fun b => ρ b ∈ W ρ).card ≤ w - r := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC] at hρ
      have hsub : (Q'.filter fun b => ρ b ∈ W ρ) ⊆
          (Finset.univ.filter fun b => ρ b ∈ W ρ) \ I' := by
        intro b hb
        simp only [hQ', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hb ⊢
        exact ⟨hb.2, hb.1.2⟩
      have hI'W : I' ⊆ Finset.univ.filter fun b => ρ b ∈ W ρ := by
        intro k hk; simpa using hρ.2 k hk
      have hcW : (Finset.univ.filter fun b => ρ b ∈ W ρ).card = (W ρ).card := by
        apply Finset.card_bij (fun b _ => ρ b)
        · intro b hb; simpa using hb
        · intro b1 _ b2 _ h; exact ρ.injective h
        · intro y hy; exact ⟨ρ.symm y, by simpa using hy, by simp⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hI'W, hcW] at this
      have := hw ρ hρ.1
      omega
    have hle : (m - r) * NI ≤ NI' * (w - r) := by
      rw [hsum, hdc]
      calc ∑ ρ ∈ Finset.univ.filter C, (Q'.filter fun b => ρ b ∈ W ρ).card
          ≤ ∑ ρ ∈ Finset.univ.filter C, (w - r) := Finset.sum_le_sum hinner
        _ = NI' * (w - r) := by rw [Finset.sum_const, smul_eq_mul]
    have hrm : r < m := by
      have := Finset.card_le_card (Finset.insert_subset (show a ∈ Finset.univ \ P0 by simp [haP]) hI'sub)
      rw [Finset.card_insert_of_notMem ha, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin] at this
      omega
    have hsubN : NI ≤ NI' := by
      apply Finset.card_le_card
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert, hC] at hρ ⊢
      exact ⟨hρ.1, hρ.2.2⟩
    have key : NI * m ≤ NI' * w := by
      by_cases hwm : m ≤ w
      · exact Nat.mul_le_mul hsubN hwm
      · push Not at hwm
        have h1 : (w - r) * m ≤ w * (m - r) := by
          rcases le_or_gt w r with h | h
          · rw [Nat.sub_eq_zero_of_le h]; simp
          · have hrm' := hrm.le
            have hw' := hwm.le
            zify [h.le, hrm']
            have hwm' : (w : ℤ) ≤ m := by exact_mod_cast hw'
            have h0 : (0 : ℤ) ≤ (r : ℤ) * ((m : ℤ) - w) := mul_nonneg (by positivity) (by linarith)
            nlinarith
        have h2 : NI * m * (m - r) ≤ NI' * w * (m - r) := by
          calc NI * m * (m - r) = ((m - r) * NI) * m := by ring
            _ ≤ (NI' * (w - r)) * m := Nat.mul_le_mul_right _ hle
            _ = NI' * ((w - r) * m) := by ring
            _ ≤ NI' * (w * (m - r)) := Nat.mul_le_mul_left _ h1
            _ = NI' * w * (m - r) := by ring
        exact Nat.le_of_mul_le_mul_right h2 (by omega)
    calc NI * m ^ (r + 1) = (NI * m) * m ^ r := by ring
      _ ≤ (NI' * w) * m ^ r := Nat.mul_le_mul_right _ key
      _ = w * (NI' * m ^ r) := by ring
      _ ≤ w * (w ^ r * (Finset.univ.filter A).card) := Nat.mul_le_mul_left _ ih'
      _ = w ^ (r + 1) * (Finset.univ.filter A).card := by ring

noncomputable def Fail (G : Fin ℓ → Fin ℓ → Prop) (a b : Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun r => ¬ (U G r ∧ G a r ∧ G r b)

lemma fail_card (hℓ : 10 ≤ ℓ) (G : Fin ℓ → Fin ℓ → Prop) (hE : Ev' G) (a b : Fin ℓ)
    (ha : U G a) (hb : U G b) : 20 * (Fail G a b \ {a, b}).card ≤ ℓ - 4 := by
  have hsub : Fail G a b \ {a, b} ⊆ ((Finset.univ.filter fun i => ¬ U G i) ∪
      (Finset.univ.filter fun j => j ≠ a ∧ ¬ G a j)) ∪
      (Finset.univ.filter fun j => j ≠ b ∧ ¬ G j b) := by
    intro r hr
    simp only [Fail, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : U G r
    · by_cases h2 : G a r
      · right; exact ⟨hr.2.2, fun h3 => hr.1 ⟨h1, h2, h3⟩⟩
      · left; right; exact ⟨hr.2.1, h2⟩
    · left; left; exact h1
  have h0 := Finset.card_le_card hsub
  have h1 : (((Finset.univ.filter fun i => ¬ U G i) ∪
      (Finset.univ.filter fun j => j ≠ a ∧ ¬ G a j)) ∪
      (Finset.univ.filter fun j => j ≠ b ∧ ¬ G j b)).card ≤
      ((Finset.univ.filter fun i => ¬ U G i) ∪
      (Finset.univ.filter fun j => j ≠ a ∧ ¬ G a j)).card +
      (Finset.univ.filter fun j => j ≠ b ∧ ¬ G j b).card := Finset.card_union_le _ _
  have h2 := Finset.card_union_le (Finset.univ.filter fun i => ¬ U G i)
      (Finset.univ.filter fun j => j ≠ a ∧ ¬ G a j)
  have h3 := ha.1
  have h4 := hb.2
  unfold Ev' at hE
  omega

lemma arith_key (X N NA m w k : ℕ) (h1 : X ≤ N) (h2 : N * m ^ k ≤ w ^ k * NA) (hm : 0 < m)
    (h20 : 20 * w ≤ m) : (X : ℝ) ≤ (1 / 20 : ℝ) ^ k * NA := by
  have hcbR : (N : ℝ) * (m : ℝ) ^ k ≤ (w : ℝ) ^ k * NA := by exact_mod_cast h2
  have hwm : (w : ℝ) / m ≤ 1 / 20 := by
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    have : (20 * w : ℝ) ≤ m := by exact_mod_cast h20
    linarith
  have hmR : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  calc (X : ℝ) ≤ N := by exact_mod_cast h1
    _ = (N * (m : ℝ) ^ k) / (m : ℝ) ^ k := by field_simp
    _ ≤ ((w : ℝ) ^ k * NA) / (m : ℝ) ^ k := by gcongr
    _ = ((w : ℝ) / m) ^ k * NA := by rw [div_pow]; field_simp
    _ ≤ (1 / 20 : ℝ) ^ k * NA := by gcongr

lemma pair_bound [NeZero ℓ] (hℓ : 10 ≤ ℓ) (G : Fin ℓ → Fin ℓ → Prop) (p : Fin ℓ × Fin ℓ)
    (hp : p ∈ (Pairs : Finset (Fin ℓ × Fin ℓ))) :
    ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
        Ev (fun x c => G (ρ x) (ρ c)) ∧ Z (fun x c => G (ρ x) (ρ c)) p).card : ℝ) ≤
      (1 / 20 : ℝ) ^ ((p.2 : ℕ) - p.1 - 1) *
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) => Ev (fun x c => G (ρ x) (ρ c))).card := by
  obtain ⟨i, j⟩ := p
  simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hij, hjh⟩ := hp
  set h := halfBlock ℓ with hh
  set P0 : Finset (Fin ℓ) := {0, h, i, j} with hP0
  set I : Finset (Fin ℓ) := Finset.Ioo i j with hI
  set A : Equiv.Perm (Fin ℓ) → Prop := fun ρ => Ev' G ∧ U G (ρ 0) ∧ U G (ρ h) with hA
  set W : Equiv.Perm (Fin ℓ) → Finset (Fin ℓ) := fun ρ =>
    if Ev' G ∧ U G (ρ i) ∧ U G (ρ j) then Fail G (ρ i) (ρ j) \ {ρ i, ρ j} else ∅ with hW
  set w := (ℓ - 4) / 20 with hw
  have hfix : ∀ (ρ : Equiv.Perm (Fin ℓ)) a b, a ∉ P0 → b ∉ P0 → ∀ x ∈ P0,
      (ρ * Equiv.swap a b) x = ρ x := by
    intro ρ a b ha hb x hx
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha hx)
      (by rintro rfl; exact hb hx)]
  have hAinv : ∀ ρ a b, a ∉ P0 → b ∉ P0 → (A (ρ * Equiv.swap a b) ↔ A ρ) := by
    intro ρ a b ha hb
    simp only [hA]
    rw [hfix ρ a b ha hb 0 (by simp [hP0]), hfix ρ a b ha hb h (by simp [hP0])]
  have hWinv : ∀ ρ a b, a ∉ P0 → b ∉ P0 → W (ρ * Equiv.swap a b) = W ρ := by
    intro ρ a b ha hb
    simp only [hW]
    rw [hfix ρ a b ha hb i (by simp [hP0]), hfix ρ a b ha hb j (by simp [hP0])]
  have hwb : ∀ ρ, A ρ → (W ρ).card ≤ w := by
    intro ρ hρ
    simp only [hW]
    split_ifs with hc
    · rw [hw, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
      exact fail_card hℓ G hc.1 _ _ hc.2.1 hc.2.2
    · simp
  have hdisj : Disjoint I P0 := by
    rw [Finset.disjoint_left]
    intro k hk hkP
    simp only [hI, Finset.mem_Ioo] at hk
    simp only [hP0, Finset.mem_insert, Finset.mem_singleton] at hkP
    rcases hkP with rfl | rfl | rfl | rfl
    · exact absurd hk.1 (Fin.not_lt_zero _)
    · exact absurd (lt_of_lt_of_le hk.2 hjh) (lt_irrefl _)
    · exact lt_irrefl _ hk.1
    · exact lt_irrefl _ hk.2
  have hcb := count_bound P0 A W w hAinv hWinv hwb I hdisj
  set m := ℓ - P0.card with hm
  have hP0c : P0.card ≤ 4 := Finset.card_le_four
  have hm4 : ℓ - 4 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hIc : I.card = (j : ℕ) - i - 1 := by
    rw [hI, Fin.card_Ioo]
  have hsub : (Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
        Ev (fun x c => G (ρ x) (ρ c)) ∧ Z (fun x c => G (ρ x) (ρ c)) (i, j)) ⊆
      Finset.univ.filter fun ρ => A ρ ∧ ∀ k ∈ I, ρ k ∈ W ρ := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    obtain ⟨hE, hZ1, hZ2, _, hZ4⟩ := hρ
    rw [Ev_comp] at hE
    rw [U_comp] at hZ1 hZ2
    refine ⟨hE, fun k hk => ?_⟩
    simp only [hI, Finset.mem_Ioo] at hk
    simp only [hW, if_pos (show Ev' G ∧ U G (ρ i) ∧ U G (ρ j) from ⟨hE.1, hZ1, hZ2⟩)]
    simp only [Finset.mem_sdiff, Fail, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hc => hZ4 k hk.1 hk.2 ⟨(U_comp G ρ k).2 hc.1, hc.2.1, hc.2.2⟩, ?_, ?_⟩
    · intro e; exact (ne_of_gt hk.1) (ρ.injective e)
    · intro e; exact (ne_of_lt hk.2) (ρ.injective e)
  have hAeq : (Finset.univ.filter A) =
      Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) => Ev (fun x c => G (ρ x) (ρ c)) := by
    ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, Ev_comp, hh]
  rw [← hAeq]
  have h1 := Finset.card_le_card hsub
  rw [hIc] at hcb
  have h20 : 20 * w ≤ m := by
    have := Nat.div_mul_le_self (ℓ - 4) 20
    rw [hw]; omega
  refine arith_key _ _ _ _ _ ((j : ℕ) - i - 1) h1 ?_ hmpos h20
  convert hcb using 4

lemma f_tail (x : ℕ) : (((6 + x : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ (6 + x) ≤
    1 / 10 * (1 / 2 : ℝ) ^ x := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    have hx : ((x : ℝ) + 8) ^ 8 ≤ 10 * ((x : ℝ) + 7) ^ 8 := by
      have h1 : ((x : ℝ) + 8) ≤ (8 / 7) * ((x : ℝ) + 7) := by
        have : (0 : ℝ) ≤ x := by positivity
        linarith
      have h2 : ((x : ℝ) + 8) ^ 8 ≤ ((8 / 7) * ((x : ℝ) + 7)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) h1 8
      rw [mul_pow] at h2
      have h3 : ((8 : ℝ) / 7) ^ 8 ≤ 10 := by norm_num
      have h4 : (0 : ℝ) ≤ ((x : ℝ) + 7) ^ 8 := by positivity
      nlinarith
    have e1 : (((6 + (x + 1) : ℕ) : ℝ) + 1) = (x : ℝ) + 8 := by push_cast; ring
    have e2 : (((6 + x : ℕ) : ℝ) + 1) = (x : ℝ) + 7 := by push_cast; ring
    rw [e2] at ih
    rw [e1, show 6 + (x + 1) = (6 + x) + 1 by ring, pow_succ, pow_succ]
    have hp : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ (6 + x) := by positivity
    have : ((x : ℝ) + 8) ^ 8 * ((1 / 20 : ℝ) ^ (6 + x) * (1 / 20)) ≤
        (((x : ℝ) + 7) ^ 8 * (1 / 20 : ℝ) ^ (6 + x)) * (1 / 2) := by
      nlinarith
    calc _ = ((x : ℝ) + 8) ^ 8 * ((1 / 20 : ℝ) ^ (6 + x) * (1 / 20)) := by ring
      _ ≤ (((x : ℝ) + 7) ^ 8 * (1 / 20 : ℝ) ^ (6 + x)) * (1 / 2) := this
      _ ≤ (1 / 10 * (1 / 2 : ℝ) ^ x) * (1 / 2) := by gcongr
      _ = _ := by ring

lemma f_sum (J : ℕ) : ∑ e ∈ Finset.range J, (((e : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ e ≤ 50 := by
  have hmono : ∑ e ∈ Finset.range J, (((e : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ e ≤
      ∑ e ∈ Finset.range (6 + J), (((e : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp at hx ⊢; omega
    · intros; positivity
  refine le_trans hmono ?_
  rw [Finset.sum_range_add]
  have h6 : ∑ e ∈ Finset.range 6, (((e : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ e ≤ 42 := by
    norm_num [Finset.sum_range_succ]
  have ht : ∑ x ∈ Finset.range J, (((6 + x : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ (6 + x) ≤ 1 / 5 := by
    calc _ ≤ ∑ x ∈ Finset.range J, 1 / 10 * (1 / 2 : ℝ) ^ x := Finset.sum_le_sum (fun x _ => f_tail x)
      _ = 1 / 10 * ∑ x ∈ Finset.range J, (1 / 2 : ℝ) ^ x := by rw [Finset.mul_sum]
      _ ≤ 1 / 10 * 2 := by gcongr; exact sum_geometric_two_le J
      _ = 1 / 5 := by norm_num
  linarith

lemma cyc_eq [NeZero ℓ] (hℓ : 2 ≤ ℓ) (p : Fin ℓ × Fin ℓ) (hp : p ∈ (Pairs : Finset (Fin ℓ × Fin ℓ))) :
    cycDist ℓ p.2 p.1 = (p.2 : ℕ) - p.1 := by
  simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [Fin.lt_def] at h1
  rw [Fin.le_def, half_val hℓ] at h2
  unfold cycDist
  rw [Nat.dist_eq_sub_of_le_right h1.le]
  apply min_eq_left
  have := Nat.div_mul_le_self ℓ 2
  omega

lemma num_bound [NeZero ℓ] (hℓ : 10 ≤ ℓ) (hℓe : Even ℓ) :
    ∑ p ∈ (Pairs : Finset (Fin ℓ × Fin ℓ)),
      ((cycDist ℓ p.2 p.1 ^ 8 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ ((p.2 : ℕ) - p.1 - 1) ≤ 25 * ℓ := by
  have hh := half_val (ℓ := ℓ) (by omega)
  set g : ℕ → ℕ → ℝ := fun i j =>
    if i < j ∧ j ≤ ℓ / 2 then (((j - i : ℕ) : ℝ)) ^ 8 * (1 / 20 : ℝ) ^ (j - i - 1) else 0 with hg
  have e1 : ∑ p ∈ (Pairs : Finset (Fin ℓ × Fin ℓ)),
      ((cycDist ℓ p.2 p.1 ^ 8 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ ((p.2 : ℕ) - p.1 - 1) =
      ∑ p : Fin ℓ × Fin ℓ, g p.1 p.2 := by
    rw [Pairs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hpp : (p.1 < p.2 ∧ p.2 ≤ halfBlock ℓ) ↔ ((p.1 : ℕ) < p.2 ∧ (p.2 : ℕ) ≤ ℓ / 2) := by
      rw [Fin.lt_def, Fin.le_def, hh]
    by_cases hc : p.1 < p.2 ∧ p.2 ≤ halfBlock ℓ
    · rw [if_pos hc, hg]
      simp only
      rw [if_pos (hpp.1 hc), cyc_eq (by omega) p (by simp [Pairs, hc])]
      push_cast; ring
    · rw [if_neg hc, hg]
      simp only
      rw [if_neg (fun h => hc (hpp.2 h))]
  rw [e1, Fintype.sum_prod_type, Finset.sum_comm]
  have e2 : ∀ j : Fin ℓ, ∑ i : Fin ℓ, g i j = ∑ i ∈ Finset.range ℓ, g i j :=
    fun j => Fin.sum_univ_eq_sum_range (fun i => g i j) ℓ
  simp only [e2]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range ℓ, g i j) ℓ]
  -- inner sum bound
  set S : ℕ → ℝ := fun j => ∑ i ∈ Finset.range ℓ, g i j with hS
  have hS0 : ∀ j, ℓ / 2 < j → S j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro i _
    simp only [hg]; rw [if_neg]; omega
  have hSle : ∀ j, j ≤ ℓ / 2 → S j ≤ 50 * (if 0 < j then 1 else 0) := by
    intro j hj
    have hjl : j ≤ ℓ := by omega
    have : S j = ∑ i ∈ Finset.range j, (((j - i : ℕ) : ℝ)) ^ 8 * (1 / 20 : ℝ) ^ (j - i - 1) := by
      simp only [hS]
      rw [← Finset.sum_range_add_sum_Ico _ hjl]
      have : ∑ i ∈ Finset.Ico j ℓ, g i j = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; simp only [Finset.mem_Ico] at hi
        simp only [hg]; rw [if_neg]; omega
      rw [this, add_zero]
      apply Finset.sum_congr rfl
      intro i hi; simp only [Finset.mem_range] at hi
      simp only [hg]; rw [if_pos ⟨hi, hj⟩]
    rw [this]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp
    · rw [if_pos h0, mul_one]
      have hr := Finset.sum_range_reflect
        (fun e => (((e : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ e) j
      have : ∑ i ∈ Finset.range j, (((j - i : ℕ) : ℝ)) ^ 8 * (1 / 20 : ℝ) ^ (j - i - 1) =
          ∑ i ∈ Finset.range j, ((((j - 1 - i : ℕ) : ℕ) : ℝ) + 1) ^ 8 * (1 / 20 : ℝ) ^ (j - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi; simp only [Finset.mem_range] at hi
        have e3 : j - i - 1 = j - 1 - i := by omega
        have e4 : ((j - i : ℕ) : ℝ) = ((j - 1 - i : ℕ) : ℝ) + 1 := by
          rw [show j - i = (j - 1 - i) + 1 by omega]; push_cast; ring
        rw [e3, e4]
      rw [this, hr]
      exact f_sum j
  have hsplit : ∑ j ∈ Finset.range ℓ, S j = ∑ j ∈ Finset.range (ℓ / 2 + 1), S j := by
    rw [← Finset.sum_range_add_sum_Ico _ (show ℓ / 2 + 1 ≤ ℓ by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (ℓ / 2 + 1) ℓ), add_zero]
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact hS0 j (by omega)
  show ∑ j ∈ Finset.range ℓ, S j ≤ 25 * ℓ
  rw [hsplit, Finset.sum_range_succ']
  have hb : ∀ j ∈ Finset.range (ℓ / 2), S (j + 1) ≤ 50 := by
    intro j hj; simp only [Finset.mem_range] at hj
    have := hSle (j + 1) (by omega)
    simpa using this
  have h0 : S 0 ≤ 0 := by have := hSle 0 (by omega); simpa using this
  have := Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  obtain ⟨r, hr⟩ := hℓe
  have : ((ℓ / 2 : ℕ) : ℝ) * 50 = 25 * ℓ := by
    rw [show ℓ / 2 = r by omega, hr]; push_cast; ring
  linarith

end WeightedSpectralSketch.LowerBound.RTEAux

open WeightedSpectralSketch.LowerBound

open Classical in
theorem solution {ℓ : ℕ} [NeZero ℓ] (hℓ : 10 ≤ ℓ) (hℓe : Even ℓ) :
    ∃ path : (Fin ℓ → Fin ℓ → Prop) → List (Fin ℓ), ∀ G : Fin ℓ → Fin ℓ → Prop,
      let U : (Fin ℓ → Fin ℓ → Prop) → Fin ℓ → Prop := fun H i =>
        100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H i j).card ≤ ℓ - 1 ∧
          100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H j i).card ≤ ℓ - 1
      let Ev : (Fin ℓ → Fin ℓ → Prop) → Prop := fun H =>
        100 * (Finset.univ.filter fun i => ¬ U H i).card < ℓ ∧ U H 0 ∧ U H (halfBlock ℓ)
      (Ev G → (path G).head? = some 0 ∧ (path G).getLast? = some (halfBlock ℓ) ∧
          (path G).IsChain (fun a c => a < c ∧ G a c)) ∧
      (∑ ρ : Equiv.Perm (Fin ℓ),
          if Ev (fun a c => G (ρ a) (ρ c)) then
            (pathCost ℓ (path fun a c => G (ρ a) (ρ c)) : ℝ) else 0) ≤
        25 * (ℓ : ℝ) *
          ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
            Ev (fun a c => G (ρ a) (ρ c))).card : ℝ) := by
  refine ⟨RTEAux.path, fun G => ?_⟩
  intro U0 Ev0
  have hEv : ∀ H, Ev0 H ↔ RTEAux.Ev H := fun H => by
    simp only [Ev0, U0, RTEAux.Ev, RTEAux.U]
    exact Iff.of_eq (by congr)
  refine ⟨fun hE => ?_, ?_⟩
  · have hv := (RTEAux.path_spec G (RTEAux.exists_valid hℓ G ((hEv G).1 hE))).1
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  set c : Fin ℓ × Fin ℓ → ℝ := fun p => ((cycDist ℓ p.2 p.1 ^ 8 : ℕ) : ℝ) with hc
  have step : ∀ ρ : Equiv.Perm (Fin ℓ),
      (if Ev0 (fun a c => G (ρ a) (ρ c)) then
        (pathCost ℓ (RTEAux.path fun a c => G (ρ a) (ρ c)) : ℝ) else 0) ≤
      ∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
        if RTEAux.Ev (fun a c => G (ρ a) (ρ c)) ∧ RTEAux.Z (fun a c => G (ρ a) (ρ c)) p
        then c p else 0 := by
    intro ρ
    by_cases hE : RTEAux.Ev (fun a c => G (ρ a) (ρ c))
    · rw [if_pos ((hEv _).2 hE)]
      have h1 := RTEAux.cost_le (fun a c => G (ρ a) (ρ c)) (RTEAux.exists_valid hℓ _ hE)
      have h2 : (pathCost ℓ (RTEAux.path fun a c => G (ρ a) (ρ c)) : ℝ) ≤
          ((∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
            if RTEAux.Z (fun a c => G (ρ a) (ρ c)) p then cycDist ℓ p.2 p.1 ^ 8 else 0 : ℕ) : ℝ) := by
        exact_mod_cast h1
      refine h2.trans (le_of_eq ?_)
      push_cast
      apply Finset.sum_congr rfl
      intro p _
      by_cases hZ : RTEAux.Z (fun a c => G (ρ a) (ρ c)) p
      · simp [hZ, hE, hc]
      · simp [hZ]
    · rw [if_neg (fun h => hE ((hEv _).1 h))]
      apply le_of_eq
      symm
      apply Finset.sum_eq_zero
      intro p _
      simp [hE]
  have hpb := RTEAux.pair_bound hℓ G
  have hnum := RTEAux.num_bound hℓ hℓe
  have hcount : (Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
      RTEAux.Ev (fun a c => G (ρ a) (ρ c))).card =
      (Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) => Ev0 (fun a c => G (ρ a) (ρ c))).card := by
    congr 1
    ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hEv _).symm
  rw [← hcount]
  calc _ ≤ ∑ ρ : Equiv.Perm (Fin ℓ), ∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
        (if RTEAux.Ev (fun a c => G (ρ a) (ρ c)) ∧ RTEAux.Z (fun a c => G (ρ a) (ρ c)) p
        then c p else 0) := Finset.sum_le_sum (fun ρ _ => step ρ)
    _ = ∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)), ∑ ρ : Equiv.Perm (Fin ℓ),
        (if RTEAux.Ev (fun a c => G (ρ a) (ρ c)) ∧ RTEAux.Z (fun a c => G (ρ a) (ρ c)) p
        then c p else 0) := Finset.sum_comm
    _ = ∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
        c p * ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
          RTEAux.Ev (fun a c => G (ρ a) (ρ c)) ∧ RTEAux.Z (fun a c => G (ρ a) (ρ c)) p).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
        c p * ((1 / 20 : ℝ) ^ ((p.2 : ℕ) - p.1 - 1) *
          ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
            RTEAux.Ev (fun a c => G (ρ a) (ρ c))).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left (hpb p hp)
      simp only [hc]; positivity
    _ = (∑ p ∈ (RTEAux.Pairs : Finset (Fin ℓ × Fin ℓ)),
        c p * (1 / 20 : ℝ) ^ ((p.2 : ℕ) - p.1 - 1)) *
          ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
            RTEAux.Ev (fun a c => G (ρ a) (ρ c))).card : ℝ) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _)
