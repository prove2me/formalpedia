-- Prove2me | solution 1 for EPRPhase.claim_3_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:28:43.630075+00:00
-- url     : https://prove2.me/submissions/04eac139-f6ec-4320-8809-c626a03288b1

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

namespace P2M_75f1d3b0

/-- Adjacency in the token graph: move one token along an edge of `G`. -/
lemma tokenGraph_adj_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (v w : KSet V k) :
    (tokenGraph G k).Adj v w ↔
      ∃ a ∈ v.1, ∃ b, b ∉ v.1 ∧ G.Adj a b ∧ w.1 = insert b (v.1.erase a) := by
  unfold tokenGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    have h' : ∃ a b, symmDiff v.1 w.1 = {a, b} ∧ a ∈ v.1 ∧ b ∈ w.1 ∧ G.Adj a b := by
      rcases h with h | ⟨a, b, hab, ha, hb, hadj⟩
      · exact h
      · exact ⟨b, a, by rw [symmDiff_comm, hab, Finset.pair_comm], hb, ha, hadj.symm⟩
    obtain ⟨a, b, hab, ha, hb, hadj⟩ := h'
    have hmem : ∀ x, x ∈ symmDiff v.1 w.1 ↔ x = a ∨ x = b := by
      intro x
      rw [hab]
      simp
    have haw : a ∉ w.1 := by
      intro haw
      have := (hmem a).2 (Or.inl rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    have hbv : b ∉ v.1 := by
      intro hbv
      have := (hmem b).2 (Or.inr rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    refine ⟨a, ha, b, hbv, hadj, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxv : x ∈ v.1
      · right
        refine ⟨?_, hxv⟩
        rintro rfl
        exact haw hx
      · left
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inr ⟨hx, hxv⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact absurd ha hxv
        · rfl
    · rintro (rfl | ⟨hxa, hxv⟩)
      · exact hb
      · by_contra hxw
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inl ⟨hxv, hxw⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact hxa rfl
        · exact hbv hxv
  · rintro ⟨a, ha, b, hb, hadj, hw⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hb ha
    refine ⟨?_, Or.inl ⟨a, b, ?_, ha, ?_, hadj⟩⟩
    · intro hvw
      subst hvw
      have h2 := ha
      rw [hw] at h2
      simp [hab] at h2
    · rw [hw]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxa : x = a
      · subst hxa
        simp [ha, hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [hb, hxa]
        · simp [hxa, hxb]
    · rw [hw]
      exact Finset.mem_insert_self _ _

lemma card_move {V : Type*} [DecidableEq V] (s : Finset V) (a b : V) (ha : a ∈ s) (hb : b ∉ s) :
    (insert b (s.erase a)).card = s.card := by
  have hb' : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
  have : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- The vertex obtained by moving the token at `x` to `y`. -/
def swapV {L k : ℕ} (v : TokV L k) (x y : Fin L ⊕ Fin (L - 1)) (hx : x ∈ v.1) (hy : y ∉ v.1) :
    TokV L k :=
  ⟨insert y (v.1.erase x), by rw [card_move v.1 x y hx hy]; exact v.2⟩

/-- There is a free vertex on the other side of any token. -/
lemma exists_other_side (L k : ℕ) (hL : 2 ≤ L) (hk2 : k ≤ L - 1) (v : TokV L k)
    (x y : Fin L ⊕ Fin (L - 1)) (hx : x ∈ v.1) (hxy : ¬ (KLL L).Adj x y) :
    ∃ z, z ∉ v.1 ∧ (KLL L).Adj x z ∧ (KLL L).Adj z y := by
  have hvk : v.1.card = k := v.2
  rcases x with x | x <;> rcases y with y | y
  · -- both left: a free right vertex
    have hlt : v.1.card < (insert (Sum.inl x : Fin L ⊕ Fin (L - 1))
        ((Finset.univ : Finset (Fin (L - 1))).map
          (Function.Embedding.inr : Fin (L - 1) ↪ Fin L ⊕ Fin (L - 1)))).card := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
        Fintype.card_fin, hvk]
      omega
    obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_map] at hz
    rcases hz with rfl | ⟨r, -, rfl⟩
    · exact absurd hx hzv
    · refine ⟨Sum.inr r, hzv, ?_, ?_⟩ <;> simp [completeBipartiteGraph_adj]
  · exact absurd (by simp [completeBipartiteGraph_adj]) hxy
  · exact absurd (by simp [completeBipartiteGraph_adj]) hxy
  · -- both right: a free left vertex
    have hlt : v.1.card < ((Finset.univ : Finset (Fin L)).map
        (Function.Embedding.inl : Fin L ↪ Fin L ⊕ Fin (L - 1))).card := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hvk]
      omega
    obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_map] at hz
    obtain ⟨l, -, rfl⟩ := hz
    refine ⟨Sum.inl l, hzv, ?_, ?_⟩ <;> simp [completeBipartiteGraph_adj]

/-- Moving any token to any free vertex stays in the same connected component. -/
lemma reach_swap (L k : ℕ) (hL : 2 ≤ L) (hk2 : k ≤ L - 1)
    (v : TokV L k) (x y : Fin L ⊕ Fin (L - 1)) (hx : x ∈ v.1) (hy : y ∉ v.1) :
    (tokenGraph (KLL L) k).Reachable v (swapV v x y hx hy) := by
  by_cases hxy : (KLL L).Adj x y
  · exact SimpleGraph.Adj.reachable ((tokenGraph_adj_iff _ _ _ _).2 ⟨x, hx, y, hy, hxy, rfl⟩)
  · obtain ⟨z, hz, hxz, hzy⟩ := exists_other_side L k hL hk2 v x y hx hxy
    have hzm : z ∈ (swapV v x z hx hz).1 := Finset.mem_insert_self _ _
    have hzx : z ≠ x := fun h => hz (h ▸ hx)
    have hyz : y ≠ z := by
      rintro rfl
      exact hzy.ne rfl
    have hy' : y ∉ (swapV v x z hx hz).1 := by
      simp only [swapV, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hyz, fun _ => hy⟩
    have h1 : (tokenGraph (KLL L) k).Adj v (swapV v x z hx hz) :=
      (tokenGraph_adj_iff _ _ _ _).2 ⟨x, hx, z, hz, hxz, rfl⟩
    have h2 : (tokenGraph (KLL L) k).Adj (swapV v x z hx hz) (swapV v x y hx hy) := by
      refine (tokenGraph_adj_iff _ _ _ _).2 ⟨z, hzm, y, hy', hzy, ?_⟩
      simp only [swapV]
      rw [Finset.erase_insert (fun h => hz (Finset.mem_of_mem_erase h))]
    exact h1.reachable.trans h2.reachable

/-- The token graph `T_k(K_{L,L-1})` is connected. -/
lemma reach_all (L k : ℕ) (hL : 2 ≤ L) (hk2 : k ≤ L - 1) :
    ∀ (n : ℕ) (u v : TokV L k), (u.1 \ v.1).card = n → (tokenGraph (KLL L) k).Reachable u v := by
  intro n
  induction n with
  | zero =>
    intro u v h
    have hsub : u.1 ⊆ v.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    have huv : u.1 = v.1 := Finset.eq_of_subset_of_card_le hsub (by rw [u.2, v.2])
    have : u = v := Subtype.ext huv
    subst this
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro u v h
    obtain ⟨x, hx⟩ : (u.1 \ v.1).Nonempty := Finset.card_pos.mp (by omega)
    have hc : (v.1 \ u.1).card = (u.1 \ v.1).card := by
      have h1 := Finset.card_sdiff_add_card_inter u.1 v.1
      have h2 := Finset.card_sdiff_add_card_inter v.1 u.1
      rw [Finset.inter_comm] at h2
      have hu : u.1.card = k := u.2
      have hv : v.1.card = k := v.2
      omega
    obtain ⟨y, hy⟩ : (v.1 \ u.1).Nonempty := Finset.card_pos.mp (by omega)
    have hx' := Finset.mem_sdiff.mp hx
    have hy' := Finset.mem_sdiff.mp hy
    have h1 := reach_swap L k hL hk2 u x y hx'.1 hy'.2
    have h2 : ((swapV u x y hx'.1 hy'.2).1 \ v.1).card = n := by
      have : (swapV u x y hx'.1 hy'.2).1 \ v.1 = (u.1 \ v.1).erase x := by
        ext z
        simp only [swapV, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzu⟩, hzv⟩
          · exact absurd hy'.1 hzv
          · exact ⟨hzx, hzu, hzv⟩
        · rintro ⟨hzx, hzu, hzv⟩
          exact ⟨Or.inr ⟨hzx, hzu⟩, hzv⟩
      rw [this, Finset.card_erase_of_mem hx, h]
      rfl
    exact h1.trans (ih _ v h2)

/-- Every vertex of `T_k(K_{L,L-1})` has a neighbour. -/
lemma exists_adj (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k) (hk2 : k ≤ L - 1) (v : TokV L k) :
    ∃ w, (tokenGraph (KLL L) k).Adj v w := by
  have hvk : v.1.card = k := v.2
  obtain ⟨x, hx⟩ : v.1.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : v.1.card < (Finset.univ : Finset (Fin L ⊕ Fin (L - 1))).card := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hvk]
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : v ≠ swapV v x y hx hy := by
    intro h
    apply hy
    rw [h]
    exact Finset.mem_insert_self _ _
  obtain ⟨p⟩ := reach_swap L k hL hk2 v x y hx hy
  obtain ⟨w, hw, -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
  exact ⟨w, hw⟩

/-- Positivity of powers of a nonnegative matrix dominating a graph with loops. -/
lemma pow_pos_of_walk {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (N : Matrix ι ι ℝ) (hN0 : ∀ i j, 0 ≤ N i j) (hdiag : ∀ i, 0 < N i i)
    (hadj : ∀ i j, G.Adj i j → 0 < N i j) :
    ∀ m : ℕ, ∀ i j, 0 ≤ (N ^ m) i j ∧ ∀ p : G.Walk i j, p.length ≤ m → 0 < (N ^ m) i j := by
  intro m
  induction m with
  | zero =>
    intro i j
    refine ⟨?_, ?_⟩
    · rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · intro p hp
      have hl : p.length = 0 := by omega
      have hij : i = j := SimpleGraph.Walk.eq_of_length_eq_zero hl
      subst hij
      simp
  | succ m ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg (fun l _ => mul_nonneg (hN0 i l) (ih l j).1), ?_⟩
    intro p hp
    apply Finset.sum_pos' (fun l _ => mul_nonneg (hN0 i l) (ih l j).1)
    cases p with
    | nil =>
      exact ⟨i, Finset.mem_univ _, mul_pos (hdiag i) ((ih i i).2 SimpleGraph.Walk.nil (by simp))⟩
    | @cons _ l _ h q =>
      refine ⟨l, Finset.mem_univ _, mul_pos (hadj _ _ h) ((ih l j).2 q ?_)⟩
      rw [SimpleGraph.Walk.length_cons] at hp
      omega

end P2M_75f1d3b0

open P2M_75f1d3b0

theorem solution (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) :
    (∀ A B, 0 ≤ Mmat a L k A B) ∧ IsIrreducibleMat (Mmat a L k) ∧
      IsPrimitiveMat (Mmat a L k) := by
  classical
  have happ : ∀ A B, Mmat a L k A B =
      a * (if A = B then ((tokenGraph (KLL L) k).degree A : ℝ) else 0) +
        (if (tokenGraph (KLL L) k).Adj A B then 1 else 0) := by
    intro A B
    simp only [Mmat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
  have hN0 : ∀ A B, 0 ≤ Mmat a L k A B := by
    intro A B
    rw [happ]
    have h1 : 0 ≤ a * (if A = B then ((tokenGraph (KLL L) k).degree A : ℝ) else 0) := by
      apply mul_nonneg (by linarith)
      split_ifs <;> positivity
    have h2 : (0 : ℝ) ≤ (if (tokenGraph (KLL L) k).Adj A B then 1 else 0) := by
      split_ifs <;> norm_num
    linarith
  have hdiag : ∀ A, 0 < Mmat a L k A A := by
    intro A
    rw [happ, if_pos rfl, if_neg (SimpleGraph.irrefl _)]
    obtain ⟨w, hw⟩ := exists_adj L k hL hk1 hk2 A
    have hdeg : 0 < (tokenGraph (KLL L) k).degree A :=
      (SimpleGraph.degree_pos_iff_exists_adj _ _).2 ⟨w, hw⟩
    have : (1 : ℝ) ≤ ((tokenGraph (KLL L) k).degree A : ℝ) := by exact_mod_cast hdeg
    nlinarith
  have hadj : ∀ A B, (tokenGraph (KLL L) k).Adj A B → 0 < Mmat a L k A B := by
    intro A B h
    rw [happ, if_neg h.ne, if_pos h]
    norm_num
  have key := pow_pos_of_walk (tokenGraph (KLL L) k) (Mmat a L k) hN0 hdiag hadj
  have hpos : ∀ A B, 0 < (Mmat a L k ^ Fintype.card (TokV L k)) A B := by
    intro A B
    obtain ⟨p⟩ := reach_all L k hL hk2 _ A B rfl
    exact (key _ A B).2 p.bypass (p.bypass_isPath.length_lt).le
  exact ⟨hN0, fun A B => ⟨_, hpos A B⟩, ⟨_, hpos⟩⟩

