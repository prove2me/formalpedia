-- Prove2me | solution 1 for ParSparseBlossom.proposition_S9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:18.033114+00:00
-- url     : https://prove2.me/submissions/a3409ee9-10dc-4570-a3f9-5fa42c5f68b1

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter ParSparseBlossom ParSparseBlossom.WGraph

section
variable {V : Type*} (W : WGraph V)

private lemma vertex_triangle (x y z : V) :
    W.vdist x z ≤ W.vdist x y + W.vdist y z := by
  unfold vdist
  refine ENNReal.le_iInf_add_iInf fun p q => iInf_le_of_le (p.append q) ?_
  simpa [walkLength] using
    (ENNReal.ofReal_add_le (p := W.walkLength p) (q := W.walkLength q))

private lemma vertex_reverse (x y : V) : W.vdist x y ≤ W.vdist y x := by
  unfold vdist
  refine le_iInf fun p => iInf_le_of_le p.reverse ?_
  simp [walkLength]

private lemma same_edge_bound (b : W.G.edgeSet) {u v : V}
    (hu : u ∈ (b : Sym2 V)) (hv : v ∈ (b : Sym2 V)) :
    W.vdist u v ≤ ENNReal.ofReal (W.w b) := by
  unfold vdist
  by_cases h : u = v
  · subst v
    refine iInf_le_of_le SimpleGraph.Walk.nil ?_
    simp [walkLength]
  have hb := (Sym2.mem_and_mem_iff h).mp ⟨hu, hv⟩
  have adj : W.G.Adj u v := by
    simpa only [hb, SimpleGraph.mem_edgeSet] using b.property
  refine iInf_le_of_le adj.toWalk ?_
  simp [walkLength, hb]

private noncomputable def gap (a b : W.G.edgeSet) : ℝ≥0∞ :=
  ⨅ (x : V) (_ : x ∈ (a : Sym2 V)) (y : V) (_ : y ∈ (b : Sym2 V)), W.vdist x y

private lemma gap_le {a b : W.G.edgeSet} {x y : V}
    (hx : x ∈ (a : Sym2 V)) (hy : y ∈ (b : Sym2 V)) :
    gap W a b ≤ W.vdist x y :=
  iInf₂_le_of_le x hx (iInf₂_le_of_le y hy le_rfl)

private lemma gap_triangle (a b c : W.G.edgeSet) :
    gap W a c ≤ gap W a b + ENNReal.ofReal (W.w b) + gap W b c := by
  simp only [gap, ENNReal.iInf_add, le_iInf_iff]
  intro x hx u hu
  simp only [ENNReal.add_iInf, le_iInf_iff]
  intro v hv y hy
  calc
    gap W a c ≤ W.vdist x y := gap_le W hx hy
    _ ≤ W.vdist x v + W.vdist v y := vertex_triangle W x v y
    _ ≤ (W.vdist x u + ENNReal.ofReal (W.w b)) + W.vdist v y :=
      add_le_add ((vertex_triangle W x u v).trans
        (add_le_add le_rfl (same_edge_bound W b hu hv))) le_rfl

private lemma edge_formula {a b : W.G.edgeSet} (h : a ≠ b) :
    W.edist a b = gap W a b + ENNReal.ofReal ((W.w a + W.w b) / 2) := by
  simp [WGraph.edist, gap, h]

private lemma edge_reverse (a b : W.G.edgeSet) : W.edist a b ≤ W.edist b a := by
  by_cases h : a = b
  · subst b
    exact le_rfl
  rw [edge_formula W h, edge_formula W (Ne.symm h), add_comm (W.w a) (W.w b)]
  refine add_le_add ?_ le_rfl
  exact le_iInf₂ fun y hy => le_iInf₂ fun x hx =>
    (gap_le W hx hy).trans (vertex_reverse W x y)

private lemma edge_triangle (hpos : W.PosWeights) (a b c : W.G.edgeSet) :
    W.edist a c ≤ W.edist a b + W.edist b c := by
  by_cases hac : a = c
  · subst c
    simp [WGraph.edist]
  by_cases hab : a = b
  · subst b
    simp [WGraph.edist]
  by_cases hbc : b = c
  · subst c
    simp [WGraph.edist]
  rw [edge_formula W hac, edge_formula W hab, edge_formula W hbc]
  have hw : ENNReal.ofReal (W.w b) + ENNReal.ofReal ((W.w a + W.w c) / 2) ≤
      ENNReal.ofReal ((W.w a + W.w b) / 2) + ENNReal.ofReal ((W.w b + W.w c) / 2) := by
    rw [← ENNReal.ofReal_add (hpos _ b.property).le
      (div_nonneg (add_nonneg (hpos _ a.property).le (hpos _ c.property).le) (by norm_num))]
    rw [show W.w b + (W.w a + W.w c) / 2 =
      (W.w a + W.w b) / 2 + (W.w b + W.w c) / 2 by ring]
    exact ENNReal.ofReal_add_le
  calc
    _ ≤ gap W a b + ENNReal.ofReal (W.w b) + gap W b c +
        ENNReal.ofReal ((W.w a + W.w c) / 2) := add_le_add (gap_triangle W a b c) le_rfl
    _ = (gap W a b + gap W b c) +
        (ENNReal.ofReal (W.w b) + ENNReal.ofReal ((W.w a + W.w c) / 2)) := by ac_rfl
    _ ≤ (gap W a b + gap W b c) +
        (ENNReal.ofReal ((W.w a + W.w b) / 2) +
          ENNReal.ofReal ((W.w b + W.w c) / 2)) := add_le_add le_rfl hw
    _ = _ := by ac_rfl

private lemma within_sum {x y z : ℝ≥0∞} {r s : ℝ}
    (h : z ≤ x + y) (hx : DLE x r) (hy : DLE y s) : DLE z (r + s) := by
  have ht := ENNReal.add_ne_top.mpr ⟨hx.1, hy.1⟩
  exact ⟨ne_top_of_le_ne_top ht h, (ENNReal.toReal_mono ht h).trans
    (ENNReal.toReal_add_le.trans (add_le_add hx.2 hy.2))⟩

end

theorem solution {V : Type*} (W : WGraph V) (hpos : W.PosWeights)
    (N N' : Set W.G.edgeSet) (hNN' : N ⊆ N') (e : W.G.edgeSet) (he : e ∈ N) (r R : ℝ)
    (hr : 0 ≤ r) (hiso : W.EIsolatedIn N' r R e) :
    W.EClustered N (2 * r) (R - r) e := by
  refine ⟨N ∩ W.eball e r, ⟨Set.inter_subset_left, ?_, ?_⟩, he, ?_⟩
  · intro a ha b hb
    rw [two_mul]
    exact within_sum ((edge_triangle W hpos a e b).trans
      (add_le_add (edge_reverse W a e) le_rfl)) ha.2 hb.2
  · intro a ha b hb hab
    have h := within_sum ((edge_triangle W hpos e b a).trans
      (add_le_add le_rfl (edge_reverse W b a))) hb.2 hab
    rw [add_sub_cancel] at h
    exact hiso.2 a (hNN' ha.1) ⟨h, fun ha' => ha.2 ⟨ha.1, ha'⟩⟩
  · simp [eball, DLE, WGraph.edist, hr]
