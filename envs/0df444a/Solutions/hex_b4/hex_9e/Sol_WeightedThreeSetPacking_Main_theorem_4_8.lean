-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:18:34.393399+00:00
-- url     : https://prove2.me/submissions/157bf3f0-f5d5-443b-967b-26bdc4ba7310

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover
import Theorems.hex_1a.hex_96.Thm_WeightedThreeSetPacking_Main_lemma_3_1
import Theorems.hex_5f.hex_8f.Thm_WeightedThreeSetPacking_Main_lemma_4_1
import Theorems.hex_25.hex_d5.Thm_WeightedThreeSetPacking_Main_lemma_4_4
import Theorems.hex_9b.hex_a7.Thm_WeightedThreeSetPacking_Main_lemma_4_5
import Theorems.hex_0c.hex_7f.Thm_WeightedThreeSetPacking_Main_high_girth_cover
import Theorems.hex_e0.hex_c2.Thm_WeightedThreeSetPacking_Main_sheetCover_squareLocal
import Theorems.hex_0c.hex_12.Thm_WeightedThreeSetPacking_Main_thiery_nonfinal_bound

open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem remaining_succ_subset (D : Analysis V) (i : ℕ) :
    remaining D (i+1) ⊆ remaining D i := by
  intro x hx
  simp only [remaining, Finset.mem_filter] at hx
  exact hx.1

theorem remaining_subset_A (D : Analysis V) : ∀ i, remaining D i ⊆ D.A
  | 0 => by simp [remaining]
  | i+1 => (remaining_succ_subset D i).trans (remaining_subset_A D i)

theorem linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hl : linked D i I u w) : linked D i J u w :=
  ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : linked D i I u w) : linked D i I w u := by
  obtain ⟨hu, hw, e, he, hl, h⟩ := h
  exact ⟨hw, hu, e, he, hl, h.symm⟩

theorem rtg_linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i I) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem rtg_linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hr : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i J) u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (linked_mono D i h hbc)

theorem component_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) (v : V) :
    component D i I v ⊆ component D i J v := by
  intro u hu
  simp only [component, Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, rtg_linked_mono D i h hu.2⟩

theorem component_eq_of_reach (D : Analysis V) (i : ℕ) (I : Finset V) {v w : V}
    (h : Relation.ReflTransGen (linked D i I) v w) :
    component D i I w = component D i I v := by
  ext u
  simp only [component, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h2⟩; exact ⟨hu, h.trans h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨hu, (rtg_linked_symm D i I h).trans h2⟩

theorem remaining_three_eq (D : Analysis V) :
    remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl

theorem mem_remaining_three (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    v ∈ remaining D 2 ∧ (component D 3 (remaining D 2) v).card < D.cutoff ∧
      component D 3 (remaining D 2) v = component D 3 D.A v := by
  rw [remaining_three_eq, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.resolve_left (by norm_num)⟩

/-- For a vertex of `remaining D 3`, its layer-3 component inside `remaining D 3`
equals its layer-3 component in all of `A`. -/
theorem component_three_eq (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    component D 3 (remaining D 3) v = component D 3 D.A v := by
  obtain ⟨hv2, hcard, hcomp⟩ := mem_remaining_three D hv
  have hR2A := remaining_subset_A D 2
  have key : ∀ w, Relation.ReflTransGen (linked D 3 (remaining D 2)) v w →
      w ∈ remaining D 3 ∧ Relation.ReflTransGen (linked D 3 (remaining D 3)) v w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc2 : c ∈ remaining D 2 := hbc.2.1
      have hreach : Relation.ReflTransGen (linked D 3 (remaining D 2)) v c := hvb.tail hbc
      have e1 := component_eq_of_reach D 3 _ hreach
      have e2 := component_eq_of_reach D 3 D.A
        (rtg_linked_mono D 3 hR2A hreach)
      have hc3 : c ∈ remaining D 3 := by
        rw [remaining_three_eq, Finset.mem_filter]
        refine ⟨hc2, by rw [e1]; exact hcard, Or.inr (by rw [e1, e2]; exact hcomp)⟩
      exact ⟨hc3, ih.2.tail ⟨ih.1, hc3, hbc.2.2⟩⟩
  apply Finset.Subset.antisymm
  · exact component_mono D 3 (remaining_subset_A D 3) v
  · rw [← hcomp]
    intro u hu
    simp only [component, Finset.mem_filter] at hu ⊢
    exact key u hu.2

theorem finalComponent_spec (D : Analysis V) {T : Finset V} (hT : FinalComponent D T) :
    ∃ v ∈ remaining D 3, T = component D 3 D.A v ∧ T ⊆ D.A ∧ T.card < D.cutoff := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨-, hcard, hcomp⟩ := mem_remaining_three D hv
  refine ⟨v, hv, component_three_eq D hv, ?_, ?_⟩
  · intro u hu; exact remaining_subset_A D 3 (Finset.mem_filter.1 hu).1
  · rw [component_three_eq D hv, ← hcomp]; exact hcard

theorem mem_neighbors (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  simp [neighbors]

theorem mem_claw (D : Analysis V) (u o : V) :
    o ∈ claw D u ↔ o ∈ D.O ∧ D.center o = u := by
  simp [claw]

/-- Claw members are the center or adjacent to it. -/
theorem claw_adj (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) : u ∈ D.A ∧ (o = u ∨ D.graph.Adj o u) := by
  rw [mem_claw] at ho
  have h := (hvalid.2.2.2.2.2 o ho.1).1
  rw [ho.2, mem_neighbors] at h
  rcases h with ⟨hu, h | ⟨x, hx, hadj⟩⟩
  · exact ⟨hu, Or.inl (Finset.mem_singleton.1 h).symm⟩
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hu, Or.inr hadj⟩

theorem claw_common (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) (hoA : o ∈ D.A) : o = u := by
  obtain ⟨huA, h | h⟩ := claw_adj D hvalid ho
  · exact h
  · exact absurd h (hvalid.2.1 o hoA u huA (D.graph.ne_of_adj h))

theorem claw_card (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) :
    (claw D u).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (hvalid.2.2.2.2.1 u hu)
  intro o ho
  have hoO := ((mem_claw D u o).1 ho).1
  rw [mem_neighbors]
  rcases (claw_adj D hvalid ho).2 with h | h
  · exact ⟨hoO, Or.inl (by simp [h])⟩
  · exact ⟨hoO, Or.inr ⟨u, by simp, h.symm⟩⟩

theorem s0_ge : (18 : ℕ) ≤ 3 * s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

theorem sqm_nonneg_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) :
    squareMass D X ≤ squareMass D Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

end L46Aux

namespace T48Aux
open L46Aux

section restrict
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The restriction of an analysis to `A ∪ O`. -/
noncomputable def restrict (D : Analysis V) : Analysis {v // v ∈ D.A ∪ D.O} where
  graph := D.graph.comap Subtype.val
  w := fun x => D.w x.1
  A := Finset.univ.filter fun x => x.1 ∈ D.A
  O := Finset.univ.filter fun x => x.1 ∈ D.O
  center := fun x => if h : D.center x.1 ∈ D.A ∪ D.O then ⟨D.center x.1, h⟩ else x

def emb (D : Analysis V) : {v // v ∈ D.A ∪ D.O} ↪ V := Function.Embedding.subtype _

theorem mass_restrict (D : Analysis V) (X : Finset {v // v ∈ D.A ∪ D.O}) :
    mass (restrict D) X = mass D (X.map (emb D)) := by
  simp [mass, restrict, emb, Finset.sum_map]

theorem map_A (D : Analysis V) : (restrict D).A.map (emb D) = D.A := by
  ext v; simp only [restrict, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv; exact ⟨⟨v, Finset.mem_union_left _ hv⟩, hv, rfl⟩

theorem map_O (D : Analysis V) : (restrict D).O.map (emb D) = D.O := by
  ext v; simp only [restrict, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv; exact ⟨⟨v, Finset.mem_union_right _ hv⟩, hv, rfl⟩

theorem map_neighbors (D : Analysis V) (X Y : Finset {v // v ∈ D.A ∪ D.O}) :
    (neighbors (restrict D) X Y).map (emb D) =
      neighbors D (X.map (emb D)) (Y.map (emb D)) := by
  ext v
  simp only [neighbors, restrict, emb, Finset.mem_map, Finset.mem_filter,
    Function.Embedding.coe_subtype, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rcases h with h | ⟨x, hx, hadj⟩
    · exact Or.inl ⟨y, h, rfl⟩
    · exact Or.inr ⟨x.1, ⟨x, hx, rfl⟩, hadj⟩
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rcases h with ⟨x, hx, hxy⟩ | ⟨_, ⟨x, hx, rfl⟩, hadj⟩
    · exact Or.inl (Subtype.ext hxy ▸ hx)
    · exact Or.inr ⟨x, hx, hadj⟩

theorem center_restrict (D : Analysis V) (hvalid : ValidAnalysis D) (x : {v // v ∈ D.A ∪ D.O})
    (hx : x.1 ∈ D.O) : ((restrict D).center x).1 = D.center x.1 := by
  have hc : D.center x.1 ∈ D.A ∪ D.O :=
    Finset.mem_union_left _ (Finset.mem_filter.1 (hvalid.2.2.2.2.2 x.1 hx).1).1
  unfold restrict; simp only; rw [dif_pos hc]

theorem map_claw (D : Analysis V) (hvalid : ValidAnalysis D) (v : {v // v ∈ D.A ∪ D.O}) :
    (claw (restrict D) v).map (emb D) = claw D v.1 := by
  ext u
  simp only [claw, emb, Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, ⟨hxO, hxc⟩, rfl⟩
    have hxO' : x.1 ∈ D.O := by simpa [restrict] using hxO
    refine ⟨hxO', ?_⟩
    rw [← center_restrict D hvalid x hxO', hxc]
  · rintro ⟨huO, huc⟩
    refine ⟨⟨u, Finset.mem_union_right _ huO⟩, ⟨by simp [restrict, huO], ?_⟩, rfl⟩
    apply Subtype.ext
    rw [center_restrict D hvalid _ huO]; exact huc

theorem valid_restrict (D : Analysis V) (hvalid : ValidAnalysis D) : ValidAnalysis (restrict D) := by
  obtain ⟨hpos, hA, hO, hdO, hdA, hc⟩ := hvalid
  have hv : ValidAnalysis D := ⟨hpos, hA, hO, hdO, hdA, hc⟩
  refine ⟨fun x _ => hpos x.1 x.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw huw hadj
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact hA u.1 hu w.1 hw (fun h => huw (Subtype.ext h)) hadj
  · intro u hu w hw huw hadj
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact hO u.1 hu w.1 hw (fun h => huw (Subtype.ext h)) hadj
  · intro o ho
    have ho' : o.1 ∈ D.O := by simpa [restrict] using ho
    rw [← Finset.card_map (emb D), map_neighbors, map_A]
    have : ({o} : Finset _).map (emb D) = {o.1} := by simp [emb]
    rw [this]; exact hdO o.1 ho'
  · intro v hv'
    have hv'' : v.1 ∈ D.A := by simpa [restrict] using hv'
    rw [← Finset.card_map (emb D), map_neighbors, map_O]
    have : ({v} : Finset _).map (emb D) = {v.1} := by simp [emb]
    rw [this]; exact hdA v.1 hv''
  · intro o ho
    have ho' : o.1 ∈ D.O := by simpa [restrict] using ho
    obtain ⟨h1, h2⟩ := hc o.1 ho'
    have hsing : ({o} : Finset _).map (emb D) = {o.1} := by simp [emb]
    have hmem : ∀ y, y ∈ neighbors (restrict D) {o} (restrict D).A ↔
        y.1 ∈ neighbors D {o.1} D.A := by
      intro y
      have := map_neighbors D {o} (restrict D).A
      rw [hsing, map_A] at this
      rw [← this]; simp [emb]
    refine ⟨(hmem _).2 (by rw [center_restrict D hv o ho']; exact h1), fun y hy => ?_⟩
    show D.w y.1 ≤ D.w ((restrict D).center o).1
    rw [center_restrict D hv o ho']; exact h2 y.1 ((hmem y).1 hy)

theorem local_restrict (D : Analysis V) (s : ℕ) (hlocal : SquareLocal D s) :
    SquareLocal (restrict D) s := by
  intro X hX hind hcard
  have hsq : ∀ Y : Finset {v // v ∈ D.A ∪ D.O},
      squareMass (restrict D) Y = squareMass D (Y.map (emb D)) := by
    intro Y; simp [squareMass, restrict, emb, Finset.sum_map]
  rw [hsq, hsq, map_neighbors, map_A]
  apply hlocal
  · intro v hv
    simp only [emb, Finset.mem_map, Function.Embedding.coe_subtype] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have := hX hx
    simp only [restrict, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at this
    simp [this]
  · intro u hu w hw huw
    simp only [emb, Finset.mem_map, Function.Embedding.coe_subtype] at hu hw
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hw
    exact hind x hx y hy (fun h => huw (congrArg Subtype.val h))
  · rwa [Finset.card_map]

theorem residualTotal_restrict (D : Analysis V) (hvalid : ValidAnalysis D) :
    residualTotal (restrict D) = residualTotal D := by
  have hres : ∀ v, residual (restrict D) v = residual D v.1 := by
    intro v
    simp only [WeightedThreeSetPacking.Main.residual]
    rw [mass_restrict, mass_restrict, map_neighbors, map_claw D hvalid, map_A]
  unfold residualTotal
  simp_rw [hres]
  have h := Finset.sum_map (restrict D).A (emb D) (fun v => WeightedThreeSetPacking.Main.residual D v)
  rw [map_A] at h
  rw [h]; rfl

end restrict

section sums
variable {W : Type} [Fintype W] [DecidableEq W]

theorem lc1 (L : Analysis W) : layerClass L 1 = L.A \ remaining L 1 := rfl
theorem lc2 (L : Analysis W) : layerClass L 2 = remaining L 1 \ remaining L 2 := rfl
theorem lc3 (L : Analysis W) : layerClass L 3 = remaining L 2 \ remaining L 3 := rfl
theorem lc4 (L : Analysis W) : layerClass L 4 = remaining L 3 := rfl

theorem sum_four (L : Analysis W) (f : W → ℝ) :
    ∑ v ∈ L.A, f v = ∑ v ∈ layerClass L 1, f v + ∑ v ∈ layerClass L 2, f v +
      ∑ v ∈ layerClass L 3, f v + ∑ v ∈ layerClass L 4, f v := by
  have h1 : remaining L 1 ⊆ L.A := remaining_subset_A L 1
  have h2 := remaining_succ_subset L 1
  have h3 := remaining_succ_subset L 2
  rw [lc1, lc2, lc3, lc4, ← Finset.sum_sdiff h1, ← Finset.sum_sdiff h2, ← Finset.sum_sdiff h3]
  ring

theorem sum_123 (L : Analysis W) (f : W → ℝ) :
    ∑ v ∈ layerClass L 1 ∪ layerClass L 2 ∪ layerClass L 3, f v =
      ∑ v ∈ layerClass L 1, f v + ∑ v ∈ layerClass L 2, f v + ∑ v ∈ layerClass L 3, f v := by
  have h2 := remaining_succ_subset L 1
  have h3 := remaining_succ_subset L 2
  have d12 : Disjoint (layerClass L 1) (layerClass L 2) := by
    rw [lc1, lc2]; exact Finset.disjoint_left.2 fun x hx hx' =>
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
  have d3 : Disjoint (layerClass L 1 ∪ layerClass L 2) (layerClass L 3) := by
    rw [lc1, lc2, lc3]
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have hx2 := (Finset.mem_sdiff.1 hx').1
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 (h2 hx2)
    · exact (Finset.mem_sdiff.1 h).2 hx2
  rw [Finset.sum_union d3, Finset.sum_union d12]

theorem sum_A_split (L : Analysis W) (f : W → ℝ) :
    ∑ v ∈ L.A, f v = ∑ v ∈ layerClass L 1 ∪ layerClass L 2 ∪ layerClass L 3, f v +
      ∑ v ∈ layerClass L 4, f v := by
  rw [sum_123, sum_four]

theorem mass_neighbors_eq (L : Analysis W) (o : W) (X : Finset W) :
    mass L (neighbors L {o} X) =
      ∑ v ∈ X, if (v ∈ ({o} : Finset W) ∨ ∃ x ∈ ({o} : Finset W), L.graph.Adj x v) then L.w v else 0 := by
  unfold mass neighbors; rw [Finset.sum_filter]

theorem nbr_four (L : Analysis W) (o : W) :
    mass L (neighbors L {o} L.A) = mass L (neighbors L {o} (layerClass L 1)) +
      mass L (neighbors L {o} (layerClass L 2)) + mass L (neighbors L {o} (layerClass L 3)) +
      mass L (neighbors L {o} (layerClass L 4)) := by
  simp only [mass_neighbors_eq]; exact sum_four L _

theorem deg_bound (L : Analysis W) (hvalid : ValidAnalysis L) (S : Finset W) (hS : S ⊆ L.A) :
    ∑ o ∈ L.O, mass L (neighbors L {o} S) ≤ 3 * mass L S := by
  simp only [mass_neighbors_eq]
  rw [Finset.sum_comm]
  unfold mass; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hw : 0 ≤ L.w v := (hvalid.1 v (Finset.mem_union_left _ (hS hv))).le
  have hcard : (L.O.filter fun o => v ∈ ({o} : Finset W) ∨ ∃ x ∈ ({o} : Finset W), L.graph.Adj x v).card ≤ 3 := by
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hvalid.2.2.2.2.1 v (hS hv))
    unfold neighbors
    refine Finset.filter_congr fun o _ => ?_
    simp only [Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have : ((L.O.filter fun o => v ∈ ({o} : Finset W) ∨ ∃ x ∈ ({o} : Finset W), L.graph.Adj x v).card : ℝ) ≤ 3 := by
    exact_mod_cast hcard
  nlinarith

theorem credit_eq (L : Analysis W) (hvalid : ValidAnalysis L) :
    layerCredit L L.A = ∑ o ∈ L.O, ∑ i ∈ Finset.range 3,
      (1 - L.threshold i) * mass L (neighbors L {o} (layerClass L (i+2))) := by
  unfold layerCredit claw
  refine Finset.sum_fiberwise_of_maps_to (g := L.center) (fun o ho => ?_) _
  exact (Finset.mem_filter.1 (hvalid.2.2.2.2.2 o ho).1).1


theorem residual_nonneg' (L : Analysis W) (v : W) : 0 ≤ WeightedThreeSetPacking.Main.residual L v :=
  le_max_right _ _

theorem final_sum (L : Analysis W) (hvalid : ValidAnalysis L) (hfix : FixedParameters L)
    (hgirth : FinalHighGirth L) (hlocal : SquareLocal L s₀) :
    layerCredit L (layerClass L 4) + (c - 3 * delta) * mass L (layerClass L 4) ≤
      slackSum L (layerClass L 4) + a * ∑ v ∈ layerClass L 4, WeightedThreeSetPacking.Main.residual L v := by
  rw [lc4]
  set S := remaining L 3 with hS
  let comps := S.image (fun v => component L 3 S v)
  have hmem : ∀ v ∈ S, v ∈ component L 3 S v := fun v hv =>
    Finset.mem_filter.2 ⟨hv, Relation.ReflTransGen.refl⟩
  have hdisj : (comps : Set (Finset W)).PairwiseDisjoint id := by
    intro T hT T' hT' hne
    simp only [comps, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hT hT'
    obtain ⟨u, -, rfl⟩ := hT
    obtain ⟨v, -, rfl⟩ := hT'
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    have e1 := component_eq_of_reach L 3 S (Finset.mem_filter.1 hx).2
    have e2 := component_eq_of_reach L 3 S (Finset.mem_filter.1 hx').2
    show component L 3 S u = component L 3 S v
    rw [← e1, e2]
  have hunion : comps.biUnion id = S := by
    ext x; simp only [comps, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨T, ⟨v, -, rfl⟩, hx⟩; exact (Finset.mem_filter.1 hx).1
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, hmem x hx⟩
  have hsum : ∀ F : W → ℝ, ∑ v ∈ S, F v = ∑ T ∈ comps, ∑ v ∈ T, F v := by
    intro F; rw [← hunion, Finset.sum_biUnion hdisj]; rfl
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hT : ∀ T ∈ comps, layerCredit L T + (c - 3 * delta) * mass L T ≤
      slackSum L T + a * ∑ v ∈ T, WeightedThreeSetPacking.Main.residual L v := by
    intro T hT
    simp only [comps, Finset.mem_image] at hT
    obtain ⟨v, hv, rfl⟩ := hT
    have hfinal : FinalComponent L (component L 3 S v) := ⟨v, hv, rfl⟩
    have hr : 0 ≤ ∑ v ∈ component L 3 S v, WeightedThreeSetPacking.Main.residual L v :=
      Finset.sum_nonneg fun u _ => residual_nonneg' L u
    by_cases h2 : 2 ≤ (component L 3 S v).card
    · have := lemma_4_4 L hvalid hfix hgirth _ hfinal hlocal h2
      nlinarith
    · have hle : (component L 3 S v).card ≤ 1 := by omega
      have hsing : component L 3 S v = {v} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hmem v hv, fun x hx =>
          Finset.card_le_one.1 hle x hx v (hmem v hv)⟩
      rw [hsing] at hfinal ⊢
      have := lemma_4_5 L hvalid hfix hgirth hlocal v hfinal
      simp only [slackSum, mass, Finset.sum_singleton]
      rw [← add_div]; linarith
  have h1 : layerCredit L S = ∑ T ∈ comps, layerCredit L T := by
    unfold layerCredit; exact hsum _
  have h2 : mass L S = ∑ T ∈ comps, mass L T := by unfold mass; exact hsum _
  have h3 : slackSum L S = ∑ T ∈ comps, slackSum L T := by unfold slackSum; exact hsum _
  have h4 : ∑ v ∈ S, WeightedThreeSetPacking.Main.residual L v =
      ∑ T ∈ comps, ∑ v ∈ T, WeightedThreeSetPacking.Main.residual L v := hsum _
  rw [h1, h2, h3, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hT

end sums

section cover
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem cover_mass (D : Analysis V) (E : Analysis W) (p : W → V) (M : ℕ)
    (hcov : SheetCover D E p M) (XD : Finset V) (XE : Finset W) (hX : ∀ x, x ∈ XE ↔ p x ∈ XD) :
    mass E XE = M * mass D XD := by
  obtain ⟨-, hfib, hw, -⟩ := hcov
  unfold mass
  simp_rw [hw]
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := XD) (fun x hx => (hX x).1 hx), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have : XE.filter (fun x => p x = v) = Finset.univ.filter (fun x => p x = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(hX x).2 (h ▸ hv), h⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    this, hfib v, nsmul_eq_mul]

end cover
end T48Aux

namespace T48Aux
open L46Aux

theorem kappa_nonneg (i : ℕ) : 0 ≤ kappa i := by
  rcases i with _ | _ | _ | i <;> simp only [kappa]
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · norm_num [a]
  · positivity

theorem s0_big : (12 : ℕ) ≤ 4 * s₀ + 2 := by
  have := s0_ge; omega

theorem key {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hlocal : SquareLocal D s₀) (hAO : ∀ v, v ∈ D.A ∪ D.O) :
    2 * mass D D.O ≤ (4 - c) * mass D D.A + a * residualTotal D := by
  obtain ⟨W, _, _, E, p, M, hcov, hg⟩ := high_girth_cover D (4 * s₀ + 2)
  let E' : Analysis W := {E with threshold := kappa, cutoff := 7}
  have hcov' : SheetCover D E' p M := hcov
  obtain ⟨pi, hcent, hclaw, hOA, hJ⟩ := lemma_4_1 D E' hvalid p M hcov'
  set L := withCenter E' pi with hLdef
  have hcovL : SheetCover D L p M := hcov
  obtain ⟨hM, hfib, hw, hA, hO, hbij⟩ := hcovL
  have hLfix : FixedParameters L := ⟨rfl, fun i _ => rfl⟩
  have hLg : ((4 * s₀ + 2 : ℕ) : ℕ∞) < L.graph.egirth := hg
  -- ValidAnalysis of the lift
  have hadjD : ∀ x y, L.graph.Adj x y → D.graph.Adj (p x) (p y) := fun x y h => (hbij x).mapsTo h
  have hindA : independent L L.A := by
    intro u hu v hv _ hadj
    have h := hadjD u v hadj
    exact hvalid.2.1 (p u) ((hA u).1 hu) (p v) ((hA v).1 hv) (D.graph.ne_of_adj h) h
  have hindO : independent L L.O := by
    intro u hu v hv _ hadj
    have h := hadjD u v hadj
    exact hvalid.2.2.1 (p u) ((hO u).1 hu) (p v) ((hO v).1 hv) (D.graph.ne_of_adj h) h
  have hsingle : ∀ (X : Finset W) (o : W), o ∈ X → independent L X →
      (neighbors L {o} X).card ≤ 1 := by
    intro X o ho hind
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have key : ∀ z ∈ neighbors L {o} X, z = o := by
      intro z hz
      rw [mem_neighbors] at hz
      obtain ⟨hzX, h | ⟨x, hx, hadj⟩⟩ := hz
      · exact Finset.mem_singleton.1 h
      · rw [Finset.mem_singleton] at hx; subst hx
        exact absurd hadj (hind x ho z hzX (L.graph.ne_of_adj hadj))
    rw [key x hx, key y hy]
  have hLvalid : ValidAnalysis L := by
    refine ⟨fun v hv => ?_, hindA, hindO, fun o ho => ?_, fun v hv => ?_, hcent⟩
    · rw [show L.w v = D.w (p v) from hw v]
      rcases Finset.mem_union.1 hv with h | h
      · exact hvalid.1 _ (Finset.mem_union_left _ ((hA v).1 h))
      · exact hvalid.1 _ (Finset.mem_union_right _ ((hO v).1 h))
    · by_cases hoA : o ∈ L.A
      · exact le_trans (hsingle _ o hoA hindA) (by norm_num)
      · exact (hOA o (Finset.mem_sdiff.2 ⟨ho, hoA⟩)).2.1
    · by_cases hvO : v ∈ L.O
      · exact le_trans (hsingle _ v hvO hindO) (by norm_num)
      · have hpvA : p v ∈ D.A := (hA v).1 hv
        refine le_trans ?_ (hvalid.2.2.2.2.1 (p v) hpvA)
        refine Finset.card_le_card_of_injOn p (fun y hy => ?_) (fun y hy z hz hyz => ?_)
        · rw [Finset.mem_coe, mem_neighbors] at hy
          obtain ⟨hyO, h | ⟨x, hx, hadj⟩⟩ := hy
          · rw [Finset.mem_singleton] at h; subst h; exact absurd hyO hvO
          · rw [Finset.mem_singleton] at hx; subst hx
            rw [Finset.mem_coe, mem_neighbors]
            exact ⟨(hO y).1 hyO, Or.inr ⟨p x, Finset.mem_singleton_self _, hadjD x y hadj⟩⟩
        · have hadj' : ∀ y ∈ (neighbors L {v} L.O : Set W), L.graph.Adj v y := by
            intro y hy
            rw [Finset.mem_coe, mem_neighbors] at hy
            obtain ⟨hyO, h | ⟨x, hx, hadj⟩⟩ := hy
            · rw [Finset.mem_singleton] at h; subst h; exact absurd hyO hvO
            · rw [Finset.mem_singleton] at hx; subst hx; exact hadj
          exact (hbij v).injOn (hadj' y hy) (hadj' z hz) hyz
  have hLlocal : SquareLocal L s₀ := sheetCover_squareLocal D L hvalid hAO p M
    ⟨hM, hfib, hw, hA, hO, hbij⟩ s₀ hlocal
  have hLlocal1 : SquareLocal L 1 := fun X hX hi hc =>
    hLlocal X hX hi (le_trans hc (by have := s0_ge; omega))
  have hFHG : FinalHighGirth L := by
    show ((2 * (7 - 1) : ℕ) : ℕ∞) < L.graph.egirth
    exact lt_of_le_of_lt (by exact_mod_cast s0_big) hLg
  have h31 := lemma_3_1 L hLvalid hLlocal1
  have hnf := thiery_nonfinal_bound L hLvalid hLfix hLg hLlocal
  have hfin := final_sum L hLvalid hLfix hFHG hLlocal
  have hres := hJ (layerClass L 4) (by rw [lc4]; exact remaining_subset_A L 3)
  -- decompositions
  have hslack : slackSum L L.A = slackSum L (layerClass L 1 ∪ layerClass L 2 ∪ layerClass L 3) +
      slackSum L (layerClass L 4) := by unfold slackSum; exact sum_A_split L _
  have hcred : layerCredit L L.A = layerCredit L (layerClass L 1 ∪ layerClass L 2 ∪ layerClass L 3) +
      layerCredit L (layerClass L 4) := by unfold layerCredit; exact sum_A_split L _
  have hcred2 := credit_eq L hLvalid
  have hmassA : mass L L.A = mass L (layerClass L 1) + mass L (layerClass L 2) +
      mass L (layerClass L 3) + mass L (layerClass L 4) := by unfold mass; exact sum_four L _
  set N := fun j => ∑ o ∈ L.O, mass L (neighbors L {o} (layerClass L j)) with hN
  have hnbr : ∑ o ∈ L.O, mass L (neighbors L {o} L.A) = N 1 + N 2 + N 3 + N 4 := by
    simp only [hN, nbr_four, Finset.sum_add_distrib]
  have hcredN : layerCredit L L.A = (1 - kappa 0) * N 2 + (1 - kappa 1) * N 3 + (1 - kappa 2) * N 4 := by
    rw [hcred2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, hN]
    rfl
  have hsub : ∀ j, layerClass L j ⊆ L.A := by
    intro j
    match j with
    | 0 => exact Finset.empty_subset _
    | 1 => rw [lc1]; exact Finset.sdiff_subset
    | 2 => rw [lc2]; exact Finset.sdiff_subset.trans (remaining_subset_A L 1)
    | 3 => rw [lc3]; exact Finset.sdiff_subset.trans (remaining_subset_A L 2)
    | 4 => rw [lc4]; exact remaining_subset_A L 3
    | _ + 5 => exact Finset.empty_subset _
  have hdeg : ∀ j, N j ≤ 3 * mass L (layerClass L j) := fun j => deg_bound L hLvalid _ (hsub j)
  have k0 := kappa_nonneg 0
  have k1 := kappa_nonneg 1
  have k2 := kappa_nonneg 2
  have hk2 : kappa 2 = a := rfl
  have hdel : delta = 1 - a := rfl
  have e2 := mul_le_mul_of_nonneg_left (hdeg 2) k0
  have e3 := mul_le_mul_of_nonneg_left (hdeg 3) k1
  have e4 := mul_le_mul_of_nonneg_left (hdeg 4) k2
  have e1 := hdeg 1
  have ha : (0 : ℝ) ≤ a := by norm_num [a]
  have hresa := mul_le_mul_of_nonneg_left hres ha
  -- inequality on the lift
  have hlift : 2 * mass L L.O ≤ (4 - c) * mass L L.A + a * (M * residualTotal D) := by
    rw [ge_iff_le] at hnf
    rw [hnbr, hslack] at h31
    rw [hcred] at hcredN
    rw [hmassA]
    rw [hk2] at e4 hcredN
    rw [hdel] at hfin
    nlinarith
  -- transfer
  have hmO := cover_mass D L p M ⟨hM, hfib, hw, hA, hO, hbij⟩ D.O L.O hO
  have hmA := cover_mass D L p M ⟨hM, hfib, hw, hA, hO, hbij⟩ D.A L.A hA
  rw [hmO, hmA] at hlift
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have : (M : ℝ) * (2 * mass D D.O) ≤ (M : ℝ) * ((4 - c) * mass D D.A + a * residualTotal D) := by
    nlinarith
  exact le_of_mul_le_mul_left this hMpos

end T48Aux

open T48Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (hlocal : SquareLocal D s₀) :
    2 * mass D D.O ≤ (4-c)*mass D D.A + a*residualTotal D ∧
    (4-c)*mass D D.A + a*residualTotal D =
      (4227/1250 : ℝ)*mass D D.A + (5433/10000 : ℝ)*residualTotal D := by
  refine ⟨?_, by norm_num [a, c]⟩
  have h := key (restrict D) (valid_restrict D hvalid) (local_restrict D s₀ hlocal)
    (fun v => by
      rcases Finset.mem_union.1 v.2 with h | h
      · exact Finset.mem_union_left _ (by simp [restrict, h])
      · exact Finset.mem_union_right _ (by simp [restrict, h]))
  rwa [mass_restrict, mass_restrict, map_O, map_A, residualTotal_restrict D hvalid] at h
