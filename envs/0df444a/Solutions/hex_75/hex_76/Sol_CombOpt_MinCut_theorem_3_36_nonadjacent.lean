-- Prove2me | solution 1 for CombOpt.MinCut.theorem_3_36_nonadjacent
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:13:09.710718+00:00
-- url     : https://prove2.me/submissions/72989610-98c1-4fff-bf14-f476a6cd3bfe

import Mathlib
import Definitions.hex_f3.hex_1e.Def_CombOpt_MinCut_CapGraph
import Definitions.hex_68.hex_32.Def_CombOpt_MinCut_CapGraph_uSum
import Definitions.hex_c7.hex_a3.Def_CombOpt_MinCut_CapGraph_delta
import Definitions.hex_0d.hex_1a.Def_CombOpt_MinCut_CapGraph_minCutValue
import Definitions.hex_8f.hex_4e.Def_CombOpt_MinCut_CapGraph_IsLegalOrdering

namespace CombOpt.MinCut.SolT336

open Classical

variable {V E : Type*} [Fintype E] (G : CapGraph V E)

/-- Capacity of the edges joining a node of `B` to `x`. -/
noncomputable def att (B : Finset V) (x : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => ∃ q ∈ B, G.ends e = s(q, x)), G.u e

/-- Capacity of the edges with ends `y, x`. -/
noncomputable def jn (y x : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => G.ends e = s(y, x)), G.u e

/-- Capacity of the edges of `δ(S)` with both ends in `B`. -/
noncomputable def cin (S B : Finset V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => e ∈ G.delta S ∧ ∀ a ∈ G.ends e, a ∈ B), G.u e

lemma mem_delta_iff (S : Finset V) (e : E) :
    e ∈ G.delta S ↔ (∃ a ∈ G.ends e, a ∈ S) ∧ ∃ b ∈ G.ends e, b ∉ S := by
  simp [CapGraph.delta]

lemma mem_delta_inter_single (B : Finset V) (x : V) (hx : x ∉ B) (e : E) :
    e ∈ G.delta B ∩ G.delta {x} ↔ ∃ q ∈ B, G.ends e = s(q, x) := by
  rw [Finset.mem_inter, mem_delta_iff, mem_delta_iff]
  induction G.ends e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Finset.mem_singleton,
      Sym2.eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases ha : a = x
      · subst ha
        exact ⟨b, by tauto, Or.inr ⟨rfl, rfl⟩⟩
      · have hb : b = x := by tauto
        subst hb
        exact ⟨a, by tauto, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨q, hq, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · refine ⟨⟨Or.inl hq, Or.inr hx⟩, Or.inr rfl, Or.inl ?_⟩
        rintro rfl; exact hx hq
      · refine ⟨⟨Or.inr hq, Or.inl hx⟩, Or.inl rfl, Or.inr ?_⟩
        rintro rfl; exact hx hq

lemma bridge (B : Finset V) (x : V) (hx : x ∉ B) :
    G.uSum (G.delta B ∩ G.delta {x}) = att G B x := by
  unfold CapGraph.uSum att
  congr 1
  ext e
  simp [mem_delta_inter_single G B x hx e]

lemma att_insert (A : Finset V) (y x : V) (hy : y ∉ A) :
    att G (insert y A) x = att G A x + jn G y x := by
  unfold att jn
  rw [← Finset.sum_union]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, exists_eq_or_imp]
    exact or_comm
  · rw [Finset.disjoint_filter]
    rintro e - ⟨q, hq, h⟩ h'
    rw [h, Sym2.eq_iff] at h'
    rcases h' with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> exact hy hq

lemma att_empty (x : V) : att G ∅ x = 0 := by simp [att]

lemma cin_nonneg (hu : ∀ e, 0 ≤ G.u e) (S B : Finset V) : 0 ≤ cin G S B :=
  Finset.sum_nonneg fun e _ => hu e

lemma cin_le (hu : ∀ e, 0 ≤ G.u e) (S B : Finset V) : cin G S B ≤ G.uSum (G.delta S) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he; exact (Finset.mem_filter.1 he).2.1
  · intro e _ _; exact hu e

lemma jn_le (hu : ∀ e, 0 ≤ G.u e) (S B B' : Finset V) (y x : V) (hBB' : B ⊆ B')
    (hy : y ∈ B') (hx : x ∈ B') (hnot : y ∉ B ∨ x ∉ B) (hopp : y ∈ S ↔ x ∉ S) :
    cin G S B + jn G y x ≤ cin G S B' := by
  unfold cin jn
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨h1, h2⟩ | h
      · exact ⟨h1, fun a ha => hBB' (h2 a ha)⟩
      · rw [mem_delta_iff, h]
        refine ⟨?_, ?_⟩
        · by_cases hyS : y ∈ S
          · exact ⟨⟨y, Sym2.mem_mk_left _ _, hyS⟩, ⟨x, Sym2.mem_mk_right _ _, hopp.1 hyS⟩⟩
          · exact ⟨⟨x, Sym2.mem_mk_right _ _, by tauto⟩, ⟨y, Sym2.mem_mk_left _ _, hyS⟩⟩
        · intro a ha
          rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
    · intro e _ _; exact hu e
  · rw [Finset.disjoint_filter]
    rintro e - ⟨-, h2⟩ h
    rw [h] at h2
    rcases hnot with h' | h'
    · exact h' (h2 y (Sym2.mem_mk_left _ _))
    · exact h' (h2 x (Sym2.mem_mk_right _ _))

lemma sw (hu : ∀ e, 0 ≤ G.u e) (w : ℕ → V) (P : ℕ → Finset V) (m : ℕ) (hm : 2 ≤ m)
    (hP1 : P 1 = {w 0}) (hPs : ∀ i, i + 1 < m → P (i + 1) = insert (w i) (P i))
    (hout : ∀ i j, i ≤ j → j < m → w j ∉ P i)
    (hleg : ∀ i j, 1 ≤ i → i < j → j < m → att G (P i) (w j) ≤ att G (P i) (w i))
    (S : Finset V) (hS : w (m - 2) ∈ S ↔ w (m - 1) ∉ S) :
    att G (P (m - 1)) (w (m - 1)) ≤ G.uSum (G.delta S) := by
  have key : ∀ i, 1 ≤ i → i < m → ∀ j, i ≤ j → j < m → (w j ∈ S ↔ w (i - 1) ∉ S) →
      att G (P i) (w j) ≤ cin G S (insert (w j) (P i)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _ j hj hjm hopp
      rw [hP1, show ({w 0} : Finset V) = insert (w 0) ∅ by simp,
        att_insert G _ _ _ (Finset.notMem_empty _), att_empty, zero_add]
      have := jn_le G hu S ∅ (insert (w j) (insert (w 0) ∅)) (w 0) (w j)
        (Finset.empty_subset _) (by simp) (by simp) (Or.inl (Finset.notMem_empty _))
        (by simp at hopp; tauto)
      linarith [cin_nonneg G hu S ∅]
    | succ i hi ih =>
      intro him j hj hjm hopp
      have hwi : w i ∉ P i := hout i i le_rfl (by omega)
      have hwj : w j ∉ P (i + 1) := hout (i + 1) j hj hjm
      rw [hPs i him] at hwj ⊢
      rw [att_insert G _ _ _ hwi]
      simp only [Nat.add_sub_cancel] at hopp
      have hij : w i ≠ w j := fun h => hwj (h ▸ Finset.mem_insert_self _ _)
      by_cases hc : (w i ∈ S ↔ w (i - 1) ∈ S)
      · have h1 := ih (by omega) j (by omega) hjm (by tauto)
        have h2 := jn_le G hu S (insert (w j) (P i)) (insert (w j) (insert (w i) (P i)))
          (w i) (w j) (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) (by simp)
          (by simp) (Or.inl (by simp [hij, hwi])) (by tauto)
        linarith
      · have h1 := ih (by omega) i le_rfl (by omega) (by tauto)
        have h0 := hleg i j hi (by omega) hjm
        have h2 := jn_le G hu S (insert (w i) (P i)) (insert (w j) (insert (w i) (P i)))
          (w i) (w j) (Finset.subset_insert _ _) (by simp) (by simp) (Or.inr hwj) (by tauto)
        linarith
  have h := key (m - 1) (by omega) (by omega) (m - 1) le_rfl (by omega)
    (by rw [show m - 1 - 1 = m - 2 by omega]; tauto)
  exact h.trans (cin_le G hu S _)


/-- `{v₁, …, v_i}` for an ordering `σ`. -/
noncomputable def pre {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) : Finset V :=
  (Finset.univ.filter (fun k : Fin n => k.val < i)).map σ.toEmbedding

lemma mem_pre {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) (k : Fin n) : σ k ∈ pre σ i ↔ k.val < i := by
  simp [pre]

lemma pre_succ {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) (hi : i < n) :
    pre σ (i + 1) = insert (σ ⟨i, hi⟩) (pre σ i) := by
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  simp only [mem_pre, Finset.mem_insert, σ.injective.eq_iff, Fin.ext_iff]
  omega

lemma pre_one {n : ℕ} (σ : Fin n ≃ V) (hn : 0 < n) : pre σ 1 = {σ ⟨0, hn⟩} := by
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  simp only [mem_pre, Finset.mem_singleton, σ.injective.eq_iff, Fin.ext_iff]
  omega

lemma leg {n : ℕ} (σ : Fin n ≃ V) (hσ : G.IsLegalOrdering σ) (i j : Fin n) (h1 : 1 ≤ i.val)
    (h2 : i < j) : att G (pre σ i.val) (σ j) ≤ att G (pre σ i.val) (σ i) := by
  have h := hσ i j h1 h2
  have e : (Finset.univ.filter (fun k : Fin n => k < i)).map σ.toEmbedding = pre σ i.val := by
    unfold pre; congr 1
  rw [e, bridge G _ _ (by rw [mem_pre]; omega), bridge G _ _ (by rw [mem_pre]; omega)] at h
  exact h

lemma star {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V)
    (hna : ∀ e, G.ends e ≠ s(σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩)) :
    G.uSum (G.delta {σ ⟨n - 1, by omega⟩}) = att G (pre σ (n - 2)) (σ ⟨n - 1, by omega⟩) := by
  rw [← bridge G _ _ (by rw [mem_pre]; simp; omega)]
  congr 1
  symm
  apply Finset.inter_eq_right.mpr
  intro e he
  rw [mem_delta_iff] at he ⊢
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := he
  rw [Finset.mem_singleton] at hax
  subst hax
  simp only [Finset.mem_singleton] at hbx
  obtain ⟨k, rfl⟩ := σ.surjective b
  refine ⟨⟨σ k, hb, ?_⟩, ⟨_, ha, by rw [mem_pre]; simp; omega⟩⟩
  rw [mem_pre]
  have hk1 : k.val ≠ n - 1 := fun h => hbx (congrArg σ (Fin.ext h))
  have hk2 : k.val ≠ n - 2 := by
    intro h
    have hk : k = ⟨n - 2, by omega⟩ := Fin.ext h
    rw [hk] at hb hbx
    exact hna e ((Sym2.mem_and_mem_iff hbx).1 ⟨hb, ha⟩)
  omega

theorem main {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E)
    (hu : ∀ e, 0 ≤ G.u e) {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) (hσ : G.IsLegalOrdering σ)
    (hna : ∀ e, G.ends e ≠ s(σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩)) :
    ((G.uSum (G.delta {σ ⟨n - 1, by omega⟩}) : ℝ) : WithTop ℝ) ≤
        G.minCutValue (σ ⟨n - 3, by omega⟩) (σ ⟨n - 1, by omega⟩) ∧
      ((G.uSum (G.delta {σ ⟨n - 1, by omega⟩}) : ℝ) : WithTop ℝ) ≤
        G.minCutValue (σ ⟨n - 3, by omega⟩) (σ ⟨n - 2, by omega⟩) := by
  rw [star G hn σ hna]
  constructor
  · apply Finset.le_inf
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Separates, xor_iff_iff_not] at hS
    rw [WithTop.coe_le_coe]
    let w : ℕ → V := fun k => if h : k < n - 2 then σ ⟨k, by omega⟩ else σ ⟨n - 1, by omega⟩
    have hwlt : ∀ k (h : k < n - 2), w k = σ ⟨k, by omega⟩ := fun k h => dif_pos h
    have hwge : ∀ k, n - 2 ≤ k → w k = σ ⟨n - 1, by omega⟩ := fun k h => dif_neg (by omega)
    have h := sw G hu w (pre σ) (n - 1) (by omega)
      (by rw [hwlt 0 (by omega)]; exact pre_one σ (by omega))
      (fun i hi => by rw [hwlt i (by omega)]; exact pre_succ σ i (by omega))
      (fun i j hij hj => by
        by_cases hj2 : j < n - 2
        · rw [hwlt j hj2, mem_pre]; simp; omega
        · rw [hwge j (by omega), mem_pre]; simp; omega)
      (fun i j hi hij hj => by
        rw [hwlt i (by omega)]
        by_cases hj2 : j < n - 2
        · rw [hwlt j hj2]
          exact leg G σ hσ ⟨i, by omega⟩ ⟨j, by omega⟩ hi (by simp [Fin.lt_def]; omega)
        · rw [hwge j (by omega)]
          exact leg G σ hσ ⟨i, by omega⟩ ⟨n - 1, by omega⟩ hi (by simp [Fin.lt_def]; omega))
      S (by
        rw [hwlt (n - 1 - 2) (by omega), hwge (n - 1 - 1) (by omega)]
        have : (⟨n - 1 - 2, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; tauto)
    rw [hwge (n - 1 - 1) (by omega), show n - 1 - 1 = n - 2 by omega] at h
    exact h
  · apply Finset.le_inf
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Separates, xor_iff_iff_not] at hS
    rw [WithTop.coe_le_coe]
    let w : ℕ → V := fun k => if h : k < n then σ ⟨k, h⟩ else σ ⟨0, by omega⟩
    have hwlt : ∀ k (h : k < n), w k = σ ⟨k, h⟩ := fun k h => dif_pos h
    have h := sw G hu w (pre σ) (n - 1) (by omega)
      (by rw [hwlt 0 (by omega)]; exact pre_one σ (by omega))
      (fun i hi => by rw [hwlt i (by omega)]; exact pre_succ σ i (by omega))
      (fun i j hij hj => by rw [hwlt j (by omega), mem_pre]; simp; omega)
      (fun i j hi hij hj => by
        rw [hwlt i (by omega), hwlt j (by omega)]
        exact leg G σ hσ ⟨i, by omega⟩ ⟨j, by omega⟩ hi (by simp [Fin.lt_def]; omega))
      S (by
        rw [hwlt (n - 1 - 2) (by omega), hwlt (n - 1 - 1) (by omega)]
        have h3 : (⟨n - 1 - 2, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
        have h2 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [h3, h2]; tauto)
    rw [hwlt (n - 1 - 1) (by omega)] at h
    have h2 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [h2, show n - 1 - 1 = n - 2 by omega] at h
    have h0 := leg G σ hσ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega)
      (by simp [Fin.lt_def]; omega)
    exact h0.trans h

end CombOpt.MinCut.SolT336

open CombOpt.MinCut in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E)
    (hu : ∀ e, 0 ≤ G.u e) {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) (hσ : G.IsLegalOrdering σ)
    (hna : ∀ e, G.ends e ≠ s(σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩)) :
    ((G.uSum (G.delta {σ ⟨n - 1, by omega⟩}) : ℝ) : WithTop ℝ) ≤
        G.minCutValue (σ ⟨n - 3, by omega⟩) (σ ⟨n - 1, by omega⟩) ∧
      ((G.uSum (G.delta {σ ⟨n - 1, by omega⟩}) : ℝ) : WithTop ℝ) ≤
        G.minCutValue (σ ⟨n - 3, by omega⟩) (σ ⟨n - 2, by omega⟩) :=
  CombOpt.MinCut.SolT336.main G hu hn σ hσ hna
