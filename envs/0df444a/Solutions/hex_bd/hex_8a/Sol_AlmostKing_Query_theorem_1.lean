-- Prove2me | solution 1 for AlmostKing.Query.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:43.234036+00:00
-- url     : https://prove2.me/submissions/4acaa8f2-aa08-4288-bc56-96d92df100db

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
import Theorems.hex_89.hex_8f.Thm_AlmostKing_Query_observation_10
import Theorems.hex_44.hex_96.Thm_AlmostKing_Query_lemma_14
import Theorems.hex_31.hex_4f.Thm_AlmostKing_Query_lemma_5
import Theorems.hex_7b.hex_de.Thm_AlmostKing_Query_lemma_7
import Theorems.hex_6b.hex_b0.Thm_AlmostKing_Query_lemma_9
open Classical
namespace AlmostKing.Query.MainSk
open AlmostKing.Query
noncomputable def askAll {n : ℕ} : List (Fin n × Fin n) → (Fin n → Fin n → Prop) →
    ((Fin n → Fin n → Prop) → QueryTree n) → QueryTree n
  | [], K, k => k K
  | e :: l, K, k => .query e.1 e.2 (askAll l (fun a b => K a b ∨ (a = e.1 ∧ b = e.2)) k)
      (askAll l (fun a b => K a b ∨ (a = e.2 ∧ b = e.1)) k)
theorem eval_query {n : ℕ} (u v : Fin n) (a b : QueryTree n) (T : Digraph (Fin n)) :
    (QueryTree.query u v a b).eval T = if T.Adj u v then a.eval T else b.eval T := by
  simp [QueryTree.eval]
theorem queries_query {n : ℕ} (u v : Fin n) (a b : QueryTree n) (T : Digraph (Fin n)) :
    (QueryTree.query u v a b).queries T = 1 + if T.Adj u v then a.queries T else b.queries T := by
  simp [QueryTree.queries]
def know {n : ℕ} (T : Digraph (Fin n)) (l : List (Fin n × Fin n)) (K : Fin n → Fin n → Prop) :
    Fin n → Fin n → Prop :=
  fun a b => K a b ∨ (((a, b) ∈ l ∨ (b, a) ∈ l) ∧ T.Adj a b)
theorem askAll_spec {n : ℕ} (T : Digraph (Fin n)) (hT : IsTournament T) :
    ∀ (l : List (Fin n × Fin n)), (∀ e ∈ l, e.1 ≠ e.2) →
    ∀ (K : Fin n → Fin n → Prop) (k : (Fin n → Fin n → Prop) → QueryTree n),
      (askAll l K k).eval T = (k (know T l K)).eval T ∧
      (askAll l K k).queries T = l.length + (k (know T l K)).queries T := by
  intro l
  induction l with
  | nil =>
    intro _ K k
    have : know T [] K = K := by funext a b; simp [know]
    simp [askAll, this]
  | cons e l ih =>
    intro hl K k
    have hl' : ∀ e ∈ l, e.1 ≠ e.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have he : e.1 ≠ e.2 := hl e (List.mem_cons_self)
    obtain ⟨u, v⟩ := e
    simp only at he
    by_cases h : T.Adj u v
    · have key : know T l (fun a b => K a b ∨ (a = u ∧ b = v)) = know T ((u, v) :: l) K := by
        funext a b
        apply propext
        simp only [know, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((h1 | ⟨rfl, rfl⟩) | ⟨h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), h⟩
          · exact Or.inr ⟨h2.elim (fun x => Or.inl (Or.inr x)) (fun x => Or.inr (Or.inr x)), h3⟩
        · rintro (h1 | ⟨h2, h3⟩)
          · exact Or.inl (Or.inl h1)
          · rcases h2 with (⟨rfl, rfl⟩ | h2) | (⟨rfl, rfl⟩ | h2)
            · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr ⟨Or.inl h2, h3⟩
            · exact absurd ⟨h3, h⟩ ((hT.2 a b (Ne.symm he)).2)
            · exact Or.inr ⟨Or.inr h2, h3⟩
      obtain ⟨h1, h2⟩ := ih hl' (fun a b => K a b ∨ (a = u ∧ b = v)) k
      refine ⟨?_, ?_⟩
      · simp only [askAll, eval_query, if_pos h]; rw [h1, key]
      · simp only [askAll, queries_query, if_pos h]; rw [h2, key]; simp; ring
    · have h' : T.Adj v u := ((hT.2 u v he).1).resolve_left h
      have key : know T l (fun a b => K a b ∨ (a = v ∧ b = u)) = know T ((u, v) :: l) K := by
        funext a b
        apply propext
        simp only [know, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((h1 | ⟨rfl, rfl⟩) | ⟨h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), h'⟩
          · exact Or.inr ⟨h2.elim (fun x => Or.inl (Or.inr x)) (fun x => Or.inr (Or.inr x)), h3⟩
        · rintro (h1 | ⟨h2, h3⟩)
          · exact Or.inl (Or.inl h1)
          · rcases h2 with (⟨rfl, rfl⟩ | h2) | (⟨rfl, rfl⟩ | h2)
            · exact absurd h3 h
            · exact Or.inr ⟨Or.inl h2, h3⟩
            · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr ⟨Or.inr h2, h3⟩
      obtain ⟨h1, h2⟩ := ih hl' (fun a b => K a b ∨ (a = v ∧ b = u)) k
      refine ⟨?_, ?_⟩
      · simp only [askAll, eval_query, if_neg h]; rw [h1, key]
      · simp only [askAll, queries_query, if_neg h]; rw [h2, key]; simp; ring
end AlmostKing.Query.MainSk
namespace AlmostKing.Query.MainSk
open AlmostKing.Query
structure L7Data (n : ℕ) where
  r : ℕ
  ℓ : ℕ
  L : ℕ
  V₀ : Finset (Fin n)
  groups : Fin r → Finset (Fin n)
  A : Fin r → Finset (Fin n)
def L7Good (η α M C : ℝ) {n : ℕ} (D : Digraph (Fin n)) (d : L7Data n) : Prop :=
  IsPartition d.V₀ d.groups ∧ (∀ i, (d.groups i).Nonempty) ∧
      (d.V₀.card : ℝ) ≤ η * n ∧ (∀ i, (d.groups i).card = d.ℓ) ∧
      ⌈1 / η⌉₊ ≤ d.r ∧ (d.r : ℝ) ≤ M ∧
      (missingPairs (groupGraph D d.groups α ((n : ℝ) ^ (-(2 : ℝ) / 3))) : ℝ) ≤
        η * (d.r : ℝ)^2 ∧
      (∀ i, d.A i ⊆ d.groups i ∧ (d.A i).card = d.L) ∧
      1 / η ≤ (d.L : ℝ) ∧ (d.L : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      ∀ i j, (groupGraph D d.groups α ((n : ℝ) ^ (-(2 : ℝ) / 3))).Adj i j →
        ∀ Z : Finset (Fin n), Z ⊆ d.A i → η * d.L ≤ (Z.card : ℝ) →
          (1 - η) * d.ℓ ≤ (((outNbhdSet D Z) ∩ d.groups j).card : ℝ)
theorem card_partition {n r : ℕ} (V₀ : Finset (Fin n)) (g : Fin r → Finset (Fin n))
    (h : IsPartition V₀ g) : n = V₀.card + ∑ i, (g i).card := by
  obtain ⟨h1, h2, h3⟩ := h
  have hU : (Finset.univ : Finset (Fin n)) = V₀ ∪ Finset.univ.biUnion g := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    exact h3 v
  have hd : Disjoint V₀ (Finset.univ.biUnion g) := by
    rw [Finset.disjoint_biUnion_right]; intro i _; exact h1 i
  have := congrArg Finset.card hU
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd,
    Finset.card_biUnion (fun i _ j _ hij => h2 i j hij)] at this
  exact this
theorem groupGraph_oriented {V : Type*} {r : ℕ} (D : Digraph V) (g : Fin r → Finset V) (α p : ℝ) :
    IsOriented (groupGraph D g α p) := by
  refine ⟨fun v h => h.1 rfl, fun u v h1 h2 => ?_⟩
  obtain ⟨-, -, -, h1⟩ := h1
  obtain ⟨-, -, -, h2⟩ := h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact absurd (h1'.trans h2') (lt_irrefl _)
theorem core {n : ℕ} (ε τ η α M C : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hτ : τ = ε / 8)
    (hη : 0 < η) (hητ : η ≤ τ)
    (T : Digraph (Fin n)) (hT : IsTournament T) (K1 K2 : Fin n → Fin n → Prop)
    (hK1 : ∀ a b, K1 a b → T.Adj a b) (hK2 : ∀ a b, K2 a b → T.Adj a b)
    (d : L7Data n) (hd : L7Good η α M C ⟨K1⟩ d) (w : Fin n)
    (hw : (1 - 2 * τ) * d.r ≤ ((outNbhdSet (groupGraph ⟨K1⟩ d.groups α ((n : ℝ) ^ (-(2 : ℝ) / 3)))
        (activeGroups ⟨K2⟩ d.A η d.L w)).card : ℝ)) :
    IsDeltaKing (⟨fun a b => K1 a b ∨ K2 a b⟩ : Digraph (Fin n)) (1 - ε) w := by
  obtain ⟨hpart, -, hV₀, hcard, -, -, -, hA, -, -, hP4⟩ := hd
  set R := groupGraph (⟨K1⟩ : Digraph (Fin n)) d.groups α ((n : ℝ) ^ (-(2 : ℝ) / 3))
  set I := activeGroups (⟨K2⟩ : Digraph (Fin n)) d.A η d.L w
  set J := outNbhdSet R I
  have hJ : ∀ j ∈ J, ∃ i ∈ I, R.Adj i j := by
    intro j hj; simpa [J, outNbhdSet] using hj
  choose! f hfI hfR using hJ
  set DD : Digraph (Fin n) := ⟨fun a b => K1 a b ∨ K2 a b⟩
  let Z : Fin d.r → Finset (Fin n) := fun j => outNbhd (⟨K2⟩ : Digraph (Fin n)) w ∩ d.A (f j)
  have hZsub : ∀ j, Z j ⊆ d.A (f j) := fun j => Finset.inter_subset_right
  have hZcard : ∀ j ∈ J, η * d.L ≤ ((Z j).card : ℝ) := by
    intro j hj
    have hi := hfI j hj
    simp only [I, activeGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : η * d.L ≤ (⌈η * d.L⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈η * d.L⌉₊ : ℝ) ≤ ((Z j).card : ℝ) := by
      exact_mod_cast (le_of_le_of_eq hi (by simp only [Z]; congr; exact Subsingleton.elim _ _))
    linarith
  have hcov : ∀ j ∈ J, (1 - η) * d.ℓ ≤ (((outNbhdSet (⟨K1⟩ : Digraph (Fin n)) (Z j)) ∩ d.groups j).card : ℝ) :=
    fun j hj => hP4 (f j) j (hfR j hj) (Z j) (hZsub j) (hZcard j hj)
  have hsub : J.biUnion (fun j => (outNbhdSet (⟨K1⟩ : Digraph (Fin n)) (Z j)) ∩ d.groups j) ⊆
      controlled DD w := by
    intro u hu
    simp only [Finset.mem_biUnion, Finset.mem_inter, outNbhdSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu
    obtain ⟨j, -, ⟨z, hz, hzu⟩, -⟩ := hu
    simp only [Z, outNbhd, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [controlled, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Or.inr ⟨z, Or.inr hz.1, Or.inl hzu⟩⟩
    rintro rfl
    have h1 := hK2 _ _ hz.1
    have h2 := hK1 _ _ hzu
    have hne : u ≠ z := by rintro rfl; exact hT.1 _ h1
    exact (hT.2 u z hne).2 ⟨h1, h2⟩
  have hdisj : (J : Set (Fin d.r)).PairwiseDisjoint
      (fun j => (outNbhdSet (⟨K1⟩ : Digraph (Fin n)) (Z j)) ∩ d.groups j) := by
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hpart.2.1 i j hij))
  have hU : (J.card : ℝ) * ((1 - η) * d.ℓ) ≤ ((controlled DD w).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at h1
    have h2 : ∑ j ∈ J, (1 - η) * (d.ℓ : ℝ) ≤
        ∑ j ∈ J, (((outNbhdSet (⟨K1⟩ : Digraph (Fin n)) (Z j)) ∩ d.groups j).card : ℝ) :=
      Finset.sum_le_sum hcov
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (∑ j ∈ J, (((outNbhdSet (⟨K1⟩ : Digraph (Fin n)) (Z j)) ∩ d.groups j).card : ℝ))
        ≤ ((controlled DD w).card : ℝ) := by exact_mod_cast h1
    linarith
  have hn : (n : ℝ) = d.V₀.card + d.r * d.ℓ := by
    have := card_partition d.V₀ d.groups hpart
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hrℓ : (1 - η) * n ≤ d.r * d.ℓ := by linarith
  have hobs := observation_10 τ η (by rw [hτ]; linarith) (by rw [hτ]; linarith) hη.le
  have hτ0 : 0 ≤ 1 - 2 * τ := by rw [hτ]; linarith
  have hη1 : 0 ≤ 1 - η := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ d.ℓ := Nat.cast_nonneg _
  have key : (1 - 2 * τ - 2 * η) * n ≤ (J.card : ℝ) * ((1 - η) * d.ℓ) := by
    calc (1 - 2 * τ - 2 * η) * n ≤ (1 - 2 * τ) * (1 - η) ^ 2 * n :=
          mul_le_mul_of_nonneg_right hobs hn0
      _ = (1 - 2 * τ) * (1 - η) * ((1 - η) * n) := by ring
      _ ≤ (1 - 2 * τ) * (1 - η) * (d.r * d.ℓ) :=
          mul_le_mul_of_nonneg_left hrℓ (mul_nonneg hτ0 hη1)
      _ = ((1 - 2 * τ) * d.r) * ((1 - η) * d.ℓ) := by ring
      _ ≤ (J.card : ℝ) * ((1 - η) * d.ℓ) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg hη1 hℓ0)
  unfold IsDeltaKing
  rw [Fintype.card_fin]
  have : (1 - ε) * ((n : ℝ) - 1) ≤ (1 - 2 * τ - 2 * η) * n := by
    rw [hτ] at hητ ⊢; nlinarith
  linarith
end AlmostKing.Query.MainSk
namespace AlmostKing.Query.MainSk
open AlmostKing.Query
noncomputable def pairList {n : ℕ} (P : Fin n → Fin n → Prop) : List (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ P e.1 e.2)).toList
theorem pairList_ne {n : ℕ} (P : Fin n → Fin n → Prop) : ∀ e ∈ pairList P, e.1 ≠ e.2 := by
  intro e he
  simp only [pairList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ne_of_lt he.1
theorem mem_pairList {n : ℕ} (P : Fin n → Fin n → Prop) (a b : Fin n) :
    ((a, b) ∈ pairList P ∨ (b, a) ∈ pairList P) ↔ (a < b ∧ P a b) ∨ (b < a ∧ P b a) := by
  simp [pairList]
theorem length_pairList_le {n : ℕ} (P : Fin n → Fin n → Prop) (Q : Finset (Fin n))
    (hP : ∀ a b, P a b → a ∈ Q ∧ b ∈ Q) : (pairList P).length ≤ Q.card ^ 2 := by
  rw [pairList, Finset.length_toList, sq, ← Finset.card_product]
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact Finset.mem_product.2 (hP _ _ he.2)
noncomputable def finalOut {n : ℕ} (hn : 0 < n) (δ : ℝ) (K : Fin n → Fin n → Prop) : Fin n :=
  if h : ∃ w, IsDeltaKing (⟨K⟩ : Digraph (Fin n)) δ w then h.choose else ⟨0, hn⟩
theorem controlled_mono {n : ℕ} (D T : Digraph (Fin n)) (h : ∀ a b, D.Adj a b → T.Adj a b)
    (w : Fin n) : controlled D w ⊆ controlled T w := by
  intro u hu
  simp only [controlled, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨h1, h2 | ⟨z, hz1, hz2⟩⟩ := hu
  · exact ⟨h1, Or.inl (h _ _ h2)⟩
  · exact ⟨h1, Or.inr ⟨z, h _ _ hz1, h _ _ hz2⟩⟩
theorem finalOut_spec {n : ℕ} (hn : 0 < n) (δ : ℝ) (K : Fin n → Fin n → Prop)
    (T : Digraph (Fin n)) (hK : ∀ a b, K a b → T.Adj a b)
    (hex : ∃ w, IsDeltaKing (⟨K⟩ : Digraph (Fin n)) δ w) :
    IsDeltaKing T δ (finalOut hn δ K) := by
  unfold finalOut
  rw [dif_pos hex]
  have := hex.choose_spec
  unfold IsDeltaKing at this ⊢
  exact this.trans (by exact_mod_cast Finset.card_le_card (controlled_mono _ T hK _))
theorem know_nil_false {n : ℕ} (T : Digraph (Fin n)) (P : Fin n → Fin n → Prop) (a b : Fin n) :
    know T (pairList P) (fun _ _ => False) a b ↔ ((a < b ∧ P a b) ∨ (b < a ∧ P b a)) ∧ T.Adj a b := by
  simp only [know, false_or]
  rw [mem_pairList]
theorem small_case {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : δ ≤ 1) :
    ∃ t : QueryTree n, ∀ T : Digraph (Fin n), IsTournament T →
      t.queries T ≤ n ^ 2 ∧ IsDeltaKing T δ (t.eval T) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨askAll (pairList (fun _ _ => True)) (fun _ _ => False)
    (fun K => .output (finalOut hn δ K)), fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := askAll_spec T hT (pairList (fun _ _ => True)) (pairList_ne _)
    (fun _ _ => False) (fun K => .output (finalOut hn δ K))
  set K := know T (pairList (fun _ _ => True)) (fun _ _ => False)
  have hK : ∀ a b, K a b ↔ T.Adj a b := by
    intro a b
    rw [show K a b ↔ _ from know_nil_false T _ a b]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases lt_trichotomy a b with h' | rfl | h'
      · exact Or.inl ⟨h', trivial⟩
      · exact absurd h (hT.1 a)
      · exact Or.inr ⟨h', trivial⟩
  refine ⟨?_, ?_⟩
  · rw [h2]
    simp only [QueryTree.queries, add_zero]
    calc (pairList (fun _ _ => True)).length ≤ (Finset.univ : Finset (Fin n)).card ^ 2 :=
          length_pairList_le _ _ (fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      _ = n ^ 2 := by simp
  · rw [h1]
    simp only [QueryTree.eval]
    apply finalOut_spec hn δ K T (fun a b h => (hK a b).1 h)
    obtain ⟨v, hv⟩ := lemma_14 T T hT hT
    refine ⟨v, ?_⟩
    unfold IsDeltaKing
    have hall : controlled (⟨K⟩ : Digraph (Fin n)) v = Finset.univ.erase v := by
      ext u
      simp only [controlled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      constructor
      · exact fun h => h.1
      · intro hu
        refine ⟨hu, ?_⟩
        rcases hv u with h | h | h | ⟨z, hz1, hz2⟩
        · exact absurd h hu
        · exact Or.inl ((hK v u).2 h)
        · exact Or.inl ((hK v u).2 h)
        · exact Or.inr ⟨z, (hK v z).2 hz1, (hK z u).2 hz2⟩
    rw [hall, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h1 : (1 : ℝ) ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact_mod_cast hn
    rw [Nat.cast_sub (by rw [Fintype.card_fin]; exact hn)]
    push_cast
    nlinarith
end AlmostKing.Query.MainSk
namespace AlmostKing.Query.MainSk
open AlmostKing.Query
theorem rpow_two_thirds_sq (n : ℕ) :
    ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num
theorem sq_le_rpow (n N : ℕ) (hn : n ≤ N) :
    ((n ^ 2 : ℕ) : ℝ) ≤ N * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add' h0 (by norm_num)]; norm_num
  have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ N := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num)
        _ = n := Real.rpow_one _
        _ ≤ N := by exact_mod_cast hn
  push_cast
  rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, h1]
  have h3 : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg h0 _
  nlinarith
theorem main_thm : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ t : QueryTree n,
      ∀ T : Digraph (Fin n), IsTournament T →
        (t.queries T : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) ∧
          IsDeltaKing T (1 - ε) (t.eval T) := by
  intro ε hε hε1
  set τ := ε / 8 with hτ
  obtain ⟨η, hη0, hηmin, h9⟩ := lemma_9 τ (by positivity) (by rw [hτ]; linarith)
  have hητ : η ≤ τ := le_trans hηmin (min_le_left _ _)
  have hη16 : η ≤ 1 / 16 := le_trans hηmin (min_le_right _ _)
  obtain ⟨α, κ, hα0, hα1, hκ0, hκ1, M, C7, hM, hC7, N7, h7⟩ := lemma_7 η hη0 hη16
  obtain ⟨N5, h5⟩ := lemma_5 κ hκ0 hκ1
  set N₀ := max N5 N7 with hN₀
  refine ⟨1 + M ^ 2 * C7 ^ 2 + N₀, by positivity, fun n hn => ?_⟩
  have hn' : 0 < n := hn
  have hrp : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hsmall : n < N₀
  · obtain ⟨t, ht⟩ := small_case hn' (1 - ε) (by linarith)
    refine ⟨t, fun T hT => ⟨?_, (ht T hT).2⟩⟩
    have h1 : (t.queries T : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast (ht T hT).1
    have h2 := sq_le_rpow n N₀ hsmall.le
    have h3 : 0 ≤ (1 + M ^ 2 * C7 ^ 2) * (n : ℝ) ^ ((4 : ℝ) / 3) :=
      mul_nonneg (by positivity) hrp
    nlinarith
  push Not at hsmall
  obtain ⟨G, hG⟩ := h5 n (le_trans (le_max_left _ _) hsmall)
  have hN7 : N7 ≤ n := le_trans (le_max_right _ _) hsmall
  let k2 : (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → QueryTree n :=
    fun K1 K2 => .output (finalOut hn' (1 - ε) (fun a b => K1 a b ∨ K2 a b))
  let k1 : (Fin n → Fin n → Prop) → QueryTree n := fun K1 =>
    if h : ∃ d : L7Data n, L7Good η α M C7 ⟨K1⟩ d then
      askAll (pairList (fun a b => a ∈ courtUnion h.choose.A ∧ b ∈ courtUnion h.choose.A))
        (fun _ _ => False) (k2 K1)
    else .output ⟨0, hn'⟩
  refine ⟨askAll (pairList G.Adj) (fun _ _ => False) k1, fun T hT => ?_⟩
  obtain ⟨e1, q1⟩ := askAll_spec T hT (pairList G.Adj) (pairList_ne _) (fun _ _ => False) k1
  set K1 := know T (pairList G.Adj) (fun _ _ => False) with hK1def
  have hK1 : ∀ a b, K1 a b ↔ G.Adj a b ∧ T.Adj a b := by
    intro a b
    rw [show K1 a b ↔ _ from know_nil_false T _ a b]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact ⟨h.2, h'⟩
      · exact ⟨h.2.symm, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨?_, h'⟩
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact Or.inl ⟨hab, h⟩
      · exact absurd h (G.irrefl)
      · exact Or.inr ⟨hab, h.symm⟩
  have hor : IsOrientation G ⟨K1⟩ := by
    refine ⟨⟨fun v h => hT.1 v ((hK1 v v).1 h).2, fun u v h1 h2 => ?_⟩,
      fun u v h => ((hK1 u v).1 h).1, fun u v h => ?_⟩
    · have hne : u ≠ v := by rintro rfl; exact hT.1 u ((hK1 u u).1 h1).2
      exact (hT.2 u v hne).2 ⟨((hK1 u v).1 h1).2, ((hK1 v u).1 h2).2⟩
    · have hne : u ≠ v := G.ne_of_adj h
      rcases (hT.2 u v hne).1 with h' | h'
      · exact Or.inl ((hK1 u v).2 ⟨h, h'⟩)
      · exact Or.inr ((hK1 v u).2 ⟨h.symm, h'⟩)
  have hex : ∃ d : L7Data n, L7Good η α M C7 ⟨K1⟩ d := by
    obtain ⟨r, ℓ, L, V₀, groups, A, hh⟩ := h7 n hN7 G hG ⟨K1⟩ hor
    exact ⟨⟨r, ℓ, L, V₀, groups, A⟩, hh⟩
  set d := hex.choose with hd_def
  have hd : L7Good η α M C7 ⟨K1⟩ d := hex.choose_spec
  set Q := courtUnion d.A with hQ
  have hk1 : k1 K1 = askAll (pairList (fun a b => a ∈ Q ∧ b ∈ Q)) (fun _ _ => False) (k2 K1) := by
    simp only [k1]; rw [dif_pos hex]
  obtain ⟨e2, q2⟩ := askAll_spec T hT (pairList (fun a b => a ∈ Q ∧ b ∈ Q)) (pairList_ne _)
    (fun _ _ => False) (k2 K1)
  set K2 := know T (pairList (fun a b => a ∈ Q ∧ b ∈ Q)) (fun _ _ => False) with hK2def
  have hK2 : ∀ a b, K2 a b ↔ (a ∈ Q ∧ b ∈ Q ∧ a ≠ b) ∧ T.Adj a b := by
    intro a b
    rw [show K2 a b ↔ _ from know_nil_false T _ a b]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact ⟨⟨h.2.1, h.2.2, ne_of_lt h.1⟩, h'⟩
      · exact ⟨⟨h.2.2, h.2.1, (ne_of_lt h.1).symm⟩, h'⟩
    · rintro ⟨⟨ha, hb, hab⟩, h'⟩
      refine ⟨?_, h'⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact Or.inl ⟨hlt, ha, hb⟩
      · exact Or.inr ⟨hlt, hb, ha⟩
  obtain ⟨hpart, hne, hV₀, hcard, hr1, hrM, hmiss, hA, hL1, hLC, hP4⟩ := hd
  have hdisjA : ∀ i j, i ≠ j → Disjoint (d.A i) (d.A j) := fun i j hij =>
    Finset.disjoint_of_subset_left (hA i).1
      (Finset.disjoint_of_subset_right (hA j).1 (hpart.2.1 i j hij))
  have hS : IsTournamentOn (⟨K2⟩ : Digraph (Fin n)) (courtUnion d.A) := by
    refine ⟨fun v _ h => ((hK2 v v).1 h).1.2.2 rfl, fun u hu v hv huv => ⟨?_, ?_⟩⟩
    · rcases (hT.2 u v huv).1 with h | h
      · exact Or.inl ((hK2 u v).2 ⟨⟨hu, hv, huv⟩, h⟩)
      · exact Or.inr ((hK2 v u).2 ⟨⟨hv, hu, huv.symm⟩, h⟩)
    · rintro ⟨h1, h2⟩
      exact (hT.2 u v huv).2 ⟨((hK2 u v).1 h1).2, ((hK2 v u).1 h2).2⟩
  obtain ⟨w, -, hw⟩ := h9 (Fin n) d.r d.L _ (groupGraph_oriented _ _ _ _) hr1 hmiss d.A hdisjA
    (fun i => (hA i).2) hL1 ⟨K2⟩ hS
  have hking := core ε τ η α M C7 hε hε1 hτ hη0 hητ T hT K1 K2 (fun a b h => ((hK1 a b).1 h).2)
    (fun a b h => ((hK2 a b).1 h).2) d ⟨hpart, hne, hV₀, hcard, hr1, hrM, hmiss, hA, hL1, hLC, hP4⟩
    w hw
  refine ⟨?_, ?_⟩
  · rw [q1, hk1, q2]
    simp only [k2, QueryTree.queries, add_zero]
    have hlen1 : ((pairList G.Adj).length : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have := hG.1
      have heq : (pairList G.Adj).length = totalEdges G := by
        simp only [pairList, Finset.length_toList, totalEdges]
      rw [heq]; exact this
    have hQc : (Q.card : ℝ) ≤ M * (C7 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      have h1 : Q.card ≤ d.r * d.L := by
        calc Q.card ≤ ∑ i, (d.A i).card := by
              rw [hQ, courtUnion]; convert Finset.card_biUnion_le
          _ = d.r * d.L := by simp [fun i => (hA i).2]
      have h2 : ((d.r * d.L : ℕ) : ℝ) ≤ M * (C7 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
        push_cast
        exact mul_le_mul hrM hLC (Nat.cast_nonneg _) hM.le
      exact le_trans (by exact_mod_cast h1) h2
    have hlen2 : ((pairList (fun a b => a ∈ Q ∧ b ∈ Q)).length : ℝ) ≤
        M ^ 2 * C7 ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have h1 := length_pairList_le (fun a b => a ∈ Q ∧ b ∈ Q) Q (fun a b h => h)
      have h2 : ((Q.card ^ 2 : ℕ) : ℝ) ≤ (M * (C7 * (n : ℝ) ^ ((2 : ℝ) / 3))) ^ 2 := by
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQc 2
      have h3 : (M * (C7 * (n : ℝ) ^ ((2 : ℝ) / 3))) ^ 2 =
          M ^ 2 * C7 ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← rpow_two_thirds_sq]; ring
      calc ((pairList (fun a b => a ∈ Q ∧ b ∈ Q)).length : ℝ) ≤ ((Q.card ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ ≤ _ := h2
        _ = _ := h3
    push_cast
    have : (0 : ℝ) ≤ N₀ * (n : ℝ) ^ ((4 : ℝ) / 3) := mul_nonneg (Nat.cast_nonneg _) hrp
    nlinarith
  · rw [e1, hk1, e2]
    simp only [k2, QueryTree.eval]
    exact finalOut_spec hn' (1 - ε) _ T
      (fun a b h => h.elim (fun h => ((hK1 a b).1 h).2) (fun h => ((hK2 a b).1 h).2)) ⟨w, hking⟩
end AlmostKing.Query.MainSk
theorem solution : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ t : AlmostKing.Query.QueryTree n,
      ∀ T : Digraph (Fin n), AlmostKing.Query.IsTournament T →
        (t.queries T : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) ∧
          AlmostKing.Query.IsDeltaKing T (1 - ε) (t.eval T) :=
  AlmostKing.Query.MainSk.main_thm
