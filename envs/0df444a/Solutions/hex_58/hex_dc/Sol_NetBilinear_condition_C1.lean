-- Prove2me | solution 1 for NetBilinear.condition_C1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:23.97163+00:00
-- url     : https://prove2.me/submissions/ac18e909-ff20-468b-9552-017f629e17c2

import Mathlib
import Definitions.hex_ea.hex_95.Def_NetBilinear_Network
import Definitions.hex_ad.hex_d2.Def_NetBilinear_IsECRAssignmentOne
import Definitions.hex_42.hex_ef.Def_NetBilinear_Network_IsECRAssignment

open NetBilinear

private theorem internal_arc_bound {V A : Type*} [Fintype V] [Fintype A]
    (G : Network V A) (Itil : Finset V) (T : G.underlying.Subgraph)
    (hT : T.verts = (Itil : Set V)) (hTree : T.coe.IsTree) :
    Itil.card ≤ {k : A | G.tail k ∈ Itil ∧ G.head k ∈ Itil}.ncard + 1 := by
  let K := {k : A | G.tail k ∈ Itil ∧ G.head k ∈ Itil}
  let ends := fun k : A => s(G.tail k, G.head k)
  have hsub : T.edgeSet ⊆ ends '' K := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      have hu : u ∈ Itil := by simpa only [hT, Finset.mem_coe] using he.fst_mem
      have hv : v ∈ Itil := by simpa only [hT, Finset.mem_coe] using he.snd_mem
      rcases he.adj_sub.2 with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · exact ⟨k, ⟨hu, hv⟩, rfl⟩
      · exact ⟨k, ⟨hv, hu⟩, Sym2.eq_swap⟩
  have hcard : T.coe.edgeSet.ncard + 1 = T.verts.ncard :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2
  rw [← Set.ncard_coe_finset Itil, ← hT, ← hcard]
  apply Nat.add_le_add_right
  calc
    T.coe.edgeSet.ncard =
        (Sym2.map (fun v : T.verts => (v : V)) '' T.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = T.edgeSet.ncard := by rw [T.image_coe_edgeSet_coe]
    _ ≤ (ends '' K).ncard := Set.ncard_le_ncard hsub
    _ ≤ K.ncard := Set.ncard_image_le

private theorem flip_real (s : Sign) : s.flip.toReal = -s.toReal := by
  cases s <;> simp [Sign.flip, Sign.toReal]

private theorem sign_real_ne_zero (s : Sign) : s.toReal ≠ 0 := by
  cases s <;> simp [Sign.toReal]

private theorem unit_agg {V A : Type*} [DecidableEq V] [DecidableEq A]
    (G : Network V A) (Itil I1 I2 : Finset V) (hdisj : Disjoint I1 I2)
    (hunion : I1 ∪ I2 = Itil) (l : A) (s σ : Sign) (k : A) :
    aggCoef G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2) (fun _ => 1) (fun _ => 1) k =
      baseContrib l σ k + s.toReal *
        ((if G.tail k ∈ Itil then 1 else 0) - (if G.head k ∈ Itil then 1 else 0)) := by
  have hsum (r : Sign) (X : Finset V) :
      (∑ t ∈ rowsWith r X, (1 : ℝ) * G.incRow t k) = ∑ i ∈ X, G.incRow (i, r) k := by
    rw [rowsWith, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
    simp
  have hflip (i : V) : G.incRow (i, s.flip) k = -G.incRow (i, s) k := by
    simp only [Network.incRow, flip_real, neg_mul]
  calc
    _ = baseContrib l σ k + ∑ i ∈ Itil, G.incRow (i, s) k := by
      rw [aggCoef, hsum, hsum, ← hunion, Finset.sum_union hdisj]
      simp only [hflip, Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]
    _ = _ := by
      simp only [Network.incRow, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem solution {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Network V A) (Itil : Finset V) (T : G.underlying.Subgraph)
    (hT : T.verts = (Itil : Set V)) (hTree : T.coe.IsTree) (l : A)
    (hl : Xor (G.tail l ∈ Itil) (G.head l ∈ Itil))
    (I1 I2 : Finset V) (hdisj : Disjoint I1 I2) (hunion : I1 ∪ I2 = Itil) (s : Sign) :
    (G.head l ∈ Itil →
        CondC1 G.incRow l s (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1)) ∧
    (G.tail l ∈ Itil →
        CondC1 G.incRow l s.flip (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1)) := by
  let K := {k : A | G.tail k ∈ Itil ∧ G.head k ∈ Itil}
  have hout : l ∉ K := ((xor_iff_or_and_not_and _ _).mp hl).2
  have hcount : (rowsWith s I1).card + (rowsWith s.flip I2).card ≤ (insert l K).ncard := by
    have hrows (r : Sign) (X : Finset V) : (rowsWith r X).card = X.card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    rw [hrows, hrows, ← Finset.card_union_of_disjoint hdisj, hunion,
      Set.ncard_insert_of_notMem hout]
    exact internal_arc_bound G Itil T hT hTree
  have hcoef := unit_agg G Itil I1 I2 hdisj hunion l s
  have hC1 (σ : Sign)
      (hzero : aggCoef G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
        (fun _ => 1) (fun _ => 1) l = 0) :
      CondC1 G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
        (fun _ => 1) (fun _ => 1) := by
    unfold CondC1
    refine hcount.trans (Set.ncard_le_ncard ?_)
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact ⟨Or.inl (by simp [baseContrib, sign_real_ne_zero]), hzero⟩
    have hne : k ≠ l := fun h => hout (h ▸ hk)
    have htail : G.tail k ∈ I1 ∪ I2 := hunion.symm ▸ hk.1
    constructor
    · have hrow (r : Sign) : (1 : ℝ) * G.incRow (G.tail k, r) k ≠ 0 := by
        simp [Network.incRow, (G.loopless k).symm, sign_real_ne_zero]
      rcases Finset.mem_union.mp htail with h | h
      · exact Or.inr (Or.inl ⟨(G.tail k, s), Finset.mem_image_of_mem _ h, hrow s⟩)
      · exact Or.inr (Or.inr ⟨(G.tail k, s.flip), Finset.mem_image_of_mem _ h, hrow s.flip⟩)
    · rw [hcoef]
      simp [baseContrib, hne, hk.1, hk.2]
  constructor
  · intro hh
    apply hC1
    have ht : G.tail l ∉ Itil := fun h => hout ⟨h, hh⟩
    rw [hcoef]
    simp [baseContrib, ht, hh]
  · intro ht
    apply hC1
    have hh : G.head l ∉ Itil := fun h => hout ⟨ht, h⟩
    rw [hcoef]
    simp [baseContrib, ht, hh, flip_real]
