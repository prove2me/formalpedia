-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:14:40.201977+00:00
-- url     : https://prove2.me/submissions/264ce8ad-0e8d-4468-b238-7be81a53f139

import Mathlib
import Definitions.hex_a1.hex_65.Def_TriFreeEst247_Main_LabelConstruction

open TriFreeEst247.Main Finset

namespace FA

open Finset

lemma fiber_six {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (s : Finset (Fin n)) (hs : s ∈ H.cliqueFinset 3) :
    ((univ.filter (fun p : Fin n × Fin n × Fin n =>
        H.Adj p.1 p.2.1 ∧ H.Adj p.2.1 p.2.2 ∧ H.Adj p.2.2 p.1)).filter
        (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = s)).card = 6 := by
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h3 := (SimpleGraph.is3Clique_triple_iff).mp hs
  obtain ⟨Hab, Hac, Hbc⟩ := h3
  have key : ((univ.filter (fun p : Fin n × Fin n × Fin n =>
        H.Adj p.1 p.2.1 ∧ H.Adj p.2.1 p.2.2 ∧ H.Adj p.2.2 p.1)).filter
        (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {a, b, c})) =
      {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)} := by
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hset⟩
      have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ (by simp)
      have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ (by simp)
      have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ (by simp)
      have nxy := H.ne_of_adj h1
      have nyz := H.ne_of_adj h2
      have nzx := H.ne_of_adj h3
      simp only [mem_insert, mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · have Hba := H.adj_symm Hab
      have Hca := H.adj_symm Hac
      have Hcb := H.adj_symm Hbc
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        refine ⟨⟨by assumption, by assumption, by assumption⟩, ?_⟩ <;>
        (ext w; simp only [mem_insert, mem_singleton] <;> tauto)
  rw [key]
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  simp [Finset.card_insert_of_notMem, hab, hac, hbc, hba, hca, hcb]

lemma sum_tri {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ x, ∑ y, ∑ z, (if H.Adj x y ∧ H.Adj y z ∧ H.Adj z x then (1:ℝ) else 0) =
      6 * ((H.cliqueFinset 3).card : ℝ) := by
  have e1 : ∑ x, ∑ y, ∑ z, (if H.Adj x y ∧ H.Adj y z ∧ H.Adj z x then (1:ℝ) else 0) =
      ∑ p : Fin n × Fin n × Fin n,
        (if H.Adj p.1 p.2.1 ∧ H.Adj p.2.1 p.2.2 ∧ H.Adj p.2.2 p.1 then (1:ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [e1, Finset.sum_boole]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n × Fin n =>
      ({p.1, p.2.1, p.2.2} : Finset (Fin n))) (t := H.cliqueFinset 3)]
  · rw [Finset.sum_congr rfl (fun s hs => fiber_six H s hs)]
    rw [Finset.sum_const, smul_eq_mul]; push_cast; ring
  · intro p hp
    simp at hp
    simp only [Finset.mem_coe]
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨hp.1, H.adj_symm hp.2.2, hp.2.1⟩

lemma sum_adj {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ x, ∑ y, (if H.Adj x y then (1:ℝ) else 0) = 2 * (H.edgeFinset.card : ℝ) := by
  have : ∀ x, ∑ y, (if H.Adj x y then (1:ℝ) else 0) = (H.degree x : ℝ) := by
    intro x
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp_rw [this]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  push_cast; ring

lemma decode_symm (lam η : ℝ) (e : Bool) (a b : Label lam η) :
    decode lam η e a b = decode lam η e b a := by
  unfold decode blockIndex
  rw [add_comm a.1 b.1]
  have h1 : ∀ i q, (a.2 i q && b.2 i q) = (b.2 i q && a.2 i q) := fun _ _ => Bool.and_comm _ _
  have h2 : (a.1 = b.1) ↔ (b.1 = a.1) := eq_comm
  simp only [h1, h2]

lemma decode_eq_true (lam η : ℝ) (e : Bool) (a b : Label lam η) :
    decode lam η e a b = true ↔ e = true ∧ decode lam η true a b = true := by
  cases e <;> simp [decode]

lemma mem_D {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y : Fin n) :
    s(x,y) ∈ decodedDeletion G lam η σ ↔ G.Adj x y ∧ decode lam η true (σ x) (σ y) = true := by
  unfold decodedDeletion edges
  simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨h, x', y', he, hd⟩
    refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · rw [decode_symm]; exact hd
  · rintro ⟨h, hd⟩; exact ⟨h, x, y, rfl, hd⟩

lemma D_sub {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) :
    decodedDeletion G lam η σ ⊆ edges G := by
  unfold decodedDeletion; exact filter_subset _ _

lemma mem_edges {n : ℕ} (G : Graph n) (x y : Fin n) : s(x,y) ∈ edges G ↔ G.Adj x y := by
  unfold edges; simp

lemma Gd_adj {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y : Fin n) :
    (edgeGraph (decodedDeletion G lam η σ)).Adj x y ↔
      G.Adj x y ∧ decode lam η true (σ x) (σ y) = true := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_D]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, G.ne_of_adj h.1⟩

lemma Gr_adj {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y : Fin n) :
    (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj x y ↔
      G.Adj x y ∧ decode lam η true (σ x) (σ y) = false := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff, mem_D, mem_edges]
  constructor
  · rintro ⟨⟨h, h2⟩, -⟩; exact ⟨h, by simpa [h] using h2⟩
  · intro h; exact ⟨⟨h.1, by simp [h.2]⟩, G.ne_of_adj h.1⟩

open Classical in
lemma del_ind {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y : Fin n) :
    deletedIndicator lam η (graphOracle G (x,y)) (σ x) (σ y) =
      if (edgeGraph (decodedDeletion G lam η σ)).Adj x y then 1 else 0 := by
  have hg : graphOracle G (x,y) = decide (G.Adj x y) := by
    unfold graphOracle; simp
  unfold deletedIndicator
  rw [hg]
  by_cases h : G.Adj x y
  · by_cases hd : decode lam η true (σ x) (σ y) = true
    · rw [if_pos ((Gd_adj G lam η σ x y).2 ⟨h, hd⟩)]
      simp [h, hd]
    · rw [if_neg (fun h' => hd ((Gd_adj G lam η σ x y).1 h').2)]
      simp [h, hd]
  · rw [if_neg (fun h' => h ((Gd_adj G lam η σ x y).1 h').1)]
    simp [h, decode]

open Classical in
lemma ret_ind {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y : Fin n) :
    retainedIndicator lam η (graphOracle G (x,y)) (σ x) (σ y) =
      if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj x y then 1 else 0 := by
  have hg : graphOracle G (x,y) = decide (G.Adj x y) := by
    unfold graphOracle; simp
  unfold retainedIndicator
  rw [hg]
  by_cases h : G.Adj x y
  · by_cases hd : decode lam η true (σ x) (σ y) = true
    · have hn : ¬(edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj x y := by
        intro h'
        have := ((Gr_adj G lam η σ x y).1 h').2
        rw [hd] at this; exact Bool.noConfusion this
      rw [if_neg hn]
      simp [h, hd]
    · have hd' : decode lam η true (σ x) (σ y) = false := by simpa using hd
      rw [if_pos ((Gr_adj G lam η σ x y).2 ⟨h, hd'⟩)]
      simp [h, hd']
  · rw [if_neg (fun h' => h ((Gr_adj G lam η σ x y).1 h').1)]
    simp [h]

open Classical in
lemma count_z {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    ∑ z, (if distinct3 x y z then (1:ℝ) else 0) = if x ≠ y then ((n:ℝ) - 2) else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [distinct3]
  · rw [if_pos hxy, Finset.sum_boole]
    have : (univ.filter (fun z => distinct3 x y z)) = (univ.erase x).erase y := by
      refine Finset.ext (fun z => ?_); rw [mem_filter, mem_erase, mem_erase]; simp only [mem_univ, true_and, and_true, distinct3]; constructor
      · rintro ⟨-, h2, h3⟩; exact ⟨fun h => h2 h.symm, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨hxy, fun h => h2 h.symm, h3⟩
    rw [this, card_erase_of_mem (by simp [Ne.symm hxy]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

open Classical in
lemma sum_distinct_mul {n : ℕ} (hn : 3 ≤ n) (f : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, (if distinct3 x y z then (1:ℝ) else 0) * f x y =
      ∑ x, ∑ y, (if x ≠ y then ((n:ℝ) - 2) else 0) * f x y := by
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [← Finset.sum_mul, count_z hn]

open Classical in
lemma count_all {n : ℕ} (hn : 3 ≤ n) :
    ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if distinct3 x y z then (1:ℝ) else 0) =
      (falling3 n : ℝ) := by
  classical
  have := sum_distinct_mul hn (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this]
  have hy : ∀ x : Fin n, ∑ y : Fin n, (if x ≠ y then ((n:ℝ) - 2) else 0) = ((n:ℝ) - 1) * ((n:ℝ) - 2) := by
    intro x
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter (fun y : Fin n => x ≠ y)) = univ.erase x := by ext; simp [eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    push_cast; ring
  simp only [hy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold falling3
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

open Classical in
lemma pointwise {n : ℕ} (G : Graph n) (lam η : ℝ) (σ : Fin n → Label lam η) (x y z : Fin n) :
    (if distinct3 x y z then graphCSP G lam η x y z (σ x) (σ y) (σ z) else 0) =
      (if distinct3 x y z then (1:ℝ) else 0) - (1 + lam)⁻¹ *
        (((n:ℝ) - 1) / (2 * (n:ℝ)) * ((if distinct3 x y z then (1:ℝ) else 0) *
            (if (edgeGraph (decodedDeletion G lam η σ)).Adj x y then (1:ℝ) else 0)) +
          lam * ((n:ℝ) - 1) * ((n:ℝ) - 2) / (6 * (n:ℝ)^2) *
            ((if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj x y then (1:ℝ) else 0) *
             (if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj y z then (1:ℝ) else 0) *
             (if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj z x then (1:ℝ) else 0))) := by
  by_cases h : distinct3 x y z
  · rw [if_pos h, if_pos h]
    unfold graphCSP localRule
    rw [del_ind, ret_ind, ret_ind, ret_ind]
    ring
  · rw [if_neg h, if_neg h]
    have hz : (if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj x y then (1:ℝ) else 0) *
             (if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj y z then (1:ℝ) else 0) *
             (if (edgeGraph (edges G \ decodedDeletion G lam η σ)).Adj z x then (1:ℝ) else 0) = 0 := by
      unfold distinct3 at h
      have : x = y ∨ y = z ∨ z = x := by tauto
      rcases this with rfl | rfl | rfl <;> simp
    rw [hz]; ring

lemma edgeFinset_eq {n : ℕ} (F : EdgeSet n) (hF : ∀ e ∈ F, ¬ e.IsDiag)
    [Fintype (edgeGraph F).edgeSet] : (edgeGraph F).edgeFinset = F := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset]
  unfold edgeGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_diff, Finset.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, hF e h⟩

lemma alg (N L d T : ℝ) (hN : 3 ≤ N) (hL : 0 ≤ L) :
    d / N^2 + L * (T / N^3) = (1 + L) * (1 - (N * (N - 1) * (N - 2) - (1 + L)⁻¹ *
      ((N - 1) / (2 * N) * ((N - 2) * (2 * d)) + L * (N - 1) * (N - 2) / (6 * N^2) * (6 * T))) /
        (N * (N - 1) * (N - 2))) := by
  have h0 : N ≠ 0 := by intro h; linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h2 : N - 2 ≠ 0 := by intro h; linarith
  have h3 : 1 + L ≠ 0 := by intro h; linarith
  field_simp
  ring

lemma falling_cast {n : ℕ} (hn : 3 ≤ n) : (falling3 n : ℝ) = (n:ℝ) * ((n:ℝ) - 1) * ((n:ℝ) - 2) := by
  unfold falling3
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

open Classical in
theorem identity {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ) (hlam : 0 ≤ lam)
    (σ : Fin n → Label lam η) :
    score G lam (decodedDeletion G lam η σ) = (1 + lam) * (1 - cspValue (graphCSP G lam η) σ) := by
  set D := decodedDeletion G lam η σ with hD
  set Gd := edgeGraph D
  set Gr := edgeGraph (edges G \ D)
  have hsum : (∑ x, ∑ y, ∑ z, if distinct3 x y z then graphCSP G lam η x y z (σ x) (σ y) (σ z) else 0) =
      (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if distinct3 x y z then (1:ℝ) else 0)) - (1 + lam)⁻¹ *
        (((n:ℝ) - 1) / (2 * (n:ℝ)) * (∑ x, ∑ y, ∑ z, (if distinct3 x y z then (1:ℝ) else 0) *
            (if Gd.Adj x y then (1:ℝ) else 0)) +
          lam * ((n:ℝ) - 1) * ((n:ℝ) - 2) / (6 * (n:ℝ)^2) *
            (∑ x, ∑ y, ∑ z, (if Gr.Adj x y then (1:ℝ) else 0) * (if Gr.Adj y z then (1:ℝ) else 0) *
              (if Gr.Adj z x then (1:ℝ) else 0))) := by
    simp only [pointwise G lam η σ]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hB : (∑ x, ∑ y, ∑ z, (if distinct3 x y z then (1:ℝ) else 0) *
      (if Gd.Adj x y then (1:ℝ) else 0)) = ((n:ℝ) - 2) * (2 * (D.card : ℝ)) := by
    rw [sum_distinct_mul hn]
    have : ∀ x y : Fin n, (if x ≠ y then ((n:ℝ) - 2) else 0) * (if Gd.Adj x y then (1:ℝ) else 0) =
        ((n:ℝ) - 2) * (if Gd.Adj x y then (1:ℝ) else 0) := by
      intro x y
      by_cases h : x = y
      · subst h; simp
      · rw [if_pos h]
    simp only [this, ← Finset.mul_sum]
    rw [sum_adj Gd, edgeFinset_eq]
    intro e he
    exact SimpleGraph.not_isDiag_of_mem_edgeSet G
      (by have := D_sub G lam η σ he; unfold edges at this; simpa using this)
  have hC : (∑ x, ∑ y, ∑ z, (if Gr.Adj x y then (1:ℝ) else 0) * (if Gr.Adj y z then (1:ℝ) else 0) *
      (if Gr.Adj z x then (1:ℝ) else 0)) = 6 * (triangles Gr : ℝ) := by
    simp only [ite_zero_mul_ite_zero, mul_one, and_assoc]
    rw [sum_tri Gr]
    unfold triangles
    congr 3
  unfold cspValue
  rw [hsum, hB, hC, count_all hn, falling_cast hn]
  unfold score edgeDensity triangleDensity
  exact alg (n:ℝ) lam (D.card : ℝ) (triangles Gr : ℝ) (by exact_mod_cast hn) hlam

lemma color_ge {η : ℝ} (hη : 0 < η ∧ η < 1 / 10) : 2 ≤ colorCount η := by
  unfold colorCount
  have : (1:ℝ) < 2 / η := by
    rw [lt_div_iff₀ hη.1]; linarith
  have := (Nat.lt_ceil (n := 1) (a := 2 / η)).2 (by exact_mod_cast this)
  omega

lemma del_bd (lam η : ℝ) (e : Bool) (a b : Label lam η) :
    0 ≤ deletedIndicator lam η e a b ∧ deletedIndicator lam η e a b ≤ 1 := by
  unfold deletedIndicator; split_ifs <;> norm_num

lemma ret_bd (lam η : ℝ) (e : Bool) (a b : Label lam η) :
    0 ≤ retainedIndicator lam η e a b ∧ retainedIndicator lam η e a b ≤ 1 := by
  unfold retainedIndicator; split_ifs <;> norm_num

theorem dense {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10) : isDense (graphCSP G lam η) := by
  have hL := color_ge hη
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hn, ?_, ?_⟩
  · unfold Label
    rw [Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ Fintype.card (Fin (colorCount η) → Fin (sampleCount lam η) → Bool) :=
      Fintype.card_pos
    nlinarith
  · intro x y z _
    refine ⟨fun a b c => ?_, ?_⟩
    · unfold graphCSP localRule
      set d := deletedIndicator lam η (graphOracle G (x, y)) a b
      set r1 := retainedIndicator lam η (graphOracle G (x, y)) a b
      set r2 := retainedIndicator lam η (graphOracle G (y, z)) b c
      set r3 := retainedIndicator lam η (graphOracle G (z, x)) c a
      have hd := del_bd lam η (graphOracle G (x, y)) a b
      have h1 := ret_bd lam η (graphOracle G (x, y)) a b
      have h2 := ret_bd lam η (graphOracle G (y, z)) b c
      have h3 := ret_bd lam η (graphOracle G (z, x)) c a
      have hα0 : 0 ≤ ((n:ℝ) - 1) / (2 * (n:ℝ)) := by apply div_nonneg <;> linarith
      have hα1 : ((n:ℝ) - 1) / (2 * (n:ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hβ0 : 0 ≤ lam * ((n:ℝ) - 1) * ((n:ℝ) - 2) / (6 * (n:ℝ)^2) := by
        apply div_nonneg
        · have : 0 ≤ ((n:ℝ) - 1) * ((n:ℝ) - 2) := by nlinarith
          nlinarith
        · positivity
      have hβ1 : lam * ((n:ℝ) - 1) * ((n:ℝ) - 2) / (6 * (n:ℝ)^2) ≤ lam := by
        rw [div_le_iff₀ (by positivity)]
        have : ((n:ℝ) - 1) * ((n:ℝ) - 2) ≤ 6 * (n:ℝ)^2 := by nlinarith
        nlinarith
      have hp0 : 0 ≤ r1 * r2 * r3 := by
        apply mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
      have hp1 : r1 * r2 * r3 ≤ 1 := by
        have : r1 * r2 ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
        exact mul_le_one₀ this h3.1 h3.2
      set α := ((n:ℝ) - 1) / (2 * (n:ℝ))
      set β := lam * ((n:ℝ) - 1) * ((n:ℝ) - 2) / (6 * (n:ℝ)^2)
      have hS0 : 0 ≤ α * d + β * r1 * r2 * r3 := by
        have := mul_nonneg hα0 hd.1
        have := mul_nonneg hβ0 hp0
        nlinarith
      have hS1 : α * d + β * r1 * r2 * r3 ≤ 1 + lam := by
        have : α * d ≤ 1 := mul_le_one₀ hα1 hd.1 hd.2
        have : β * (r1 * r2 * r3) ≤ lam := by
          calc β * (r1 * r2 * r3) ≤ β * 1 := mul_le_mul_of_nonneg_left hp1 hβ0
            _ ≤ lam := by linarith
        nlinarith
      have hpos : 0 < 1 + lam := by linarith
      constructor
      · have : (1 + lam)⁻¹ * (α * d + β * r1 * r2 * r3) ≤ 1 := by
          rw [inv_mul_le_iff₀ hpos]; linarith
        linarith
      · have : 0 ≤ (1 + lam)⁻¹ * (α * d + β * r1 * r2 * r3) :=
          mul_nonneg (inv_nonneg.2 hpos.le) hS0
        linarith
    · let c0 : Fin (colorCount η) := ⟨0, by omega⟩
      let c1 : Fin (colorCount η) := ⟨1, by omega⟩
      let a : Label lam η := (c0, fun _ _ => false)
      let b : Label lam η := (c1, fun _ _ => false)
      have hab : ∀ e, decode lam η e a b = false := by
        intro e
        unfold decode
        have hne : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
        simp [a, b, hne]
      have hbb : ∀ e, decode lam η e b b = e := by
        intro e; unfold decode; simp
      refine ⟨a, b, b, ?_⟩
      unfold graphCSP localRule deletedIndicator retainedIndicator
      simp [hab, hbb]

end FA

theorem solution {n : ℕ} (hn : 3 ≤ n) (G : TriFreeEst247.Main.Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10) :
    TriFreeEst247.Main.isDense (TriFreeEst247.Main.graphCSP G lam η) ∧
    ∀ σ : Fin n → TriFreeEst247.Main.Label lam η,
      TriFreeEst247.Main.score G lam (TriFreeEst247.Main.decodedDeletion G lam η σ) =
        (1 + lam) * (1 - TriFreeEst247.Main.cspValue (TriFreeEst247.Main.graphCSP G lam η) σ) :=
  ⟨FA.dense hn G lam η hlam hη, fun σ => FA.identity hn G lam η hlam σ⟩
