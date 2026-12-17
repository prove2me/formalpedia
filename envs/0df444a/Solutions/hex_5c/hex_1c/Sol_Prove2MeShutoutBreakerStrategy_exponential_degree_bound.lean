-- Prove2me | solution 1 for Prove2MeShutoutBreakerStrategy.exponential_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:49:45.56199+00:00
-- url     : https://prove2.me/submissions/a5f97353-17e2-4027-83cc-babe56701e79

import Definitions.hex_c0.hex_0c.Def_Prove2MeShutoutBreakerStrategy

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/CiobaSavvasShutoutDefs.lean, lean/Conjectures/CiobaSavvasShutoutRiskRegion.lean, lean/Conjectures/CiobaSavvasShutoutStrategy.lean, lean/Conjectures/CiobaSavvasShutout.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.CiobaSavvasShutoutDefs.lean

/-!
# Cioba–Savvas Shutout Number Conjecture — Core Definitions

Literal definitions for the Maker–Breaker shutout game on a finite simple graph `G`:
- Board states (`ValidBoard`), unclaimed edges (`freeEdges`), Maker/Breaker degrees;
- Immediate shutout convention (`MakerWinsImmediate`, `BreakerWinsImmediate`, `tau`)
  versus Cioba–Savvas's free `s`-star convention checked after Breaker's reply
  (`MakerWinsFreeStar`, `BreakerWinsFreeStar`, `sigma`);
- Finite determinacy, timing comparison (`sigma ≥ tau`), and graph-isomorphism invariance;
- The local Shearer independence polynomial `Q_U(z)` (`indepPoly`), risk region `ℛ(G)`
  (`InRiskRegion`, `InRiskRegionOn`), and deletion ratio `R_v(U)` (`riskRatio`).
-/

open Finset
open scoped BigOperators

namespace Conjectures.CiobaSavvasShutout

section GameDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A valid board state consists of disjoint subsets `M` (Maker) and `B` (Breaker)
of the edges of `G`. -/
def ValidBoard (G : SimpleGraph V) [DecidableRel G.Adj] (M B : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ B ⊆ G.edgeFinset ∧ Disjoint M B

/-- The currently unclaimed edges of `G`. -/
def freeEdges (G : SimpleGraph V) [DecidableRel G.Adj] (M B : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  G.edgeFinset \ (M ∪ B)

/-- The number of Maker edges incident to vertex `v`. -/
def makerDeg (M : Finset (Sym2 V)) (v : V) : ℕ :=
  #{e ∈ M | v ∈ e}

/-- The number of Breaker edges incident to vertex `v`. -/
def breakerDeg (B : Finset (Sym2 V)) (v : V) : ℕ :=
  #{e ∈ B | v ∈ e}

/-- Shutout condition with parameter `s`: some vertex has at least `s` Maker edges
and no Breaker edge. -/
def HasShutout (s : ℕ) (M B : Finset (Sym2 V)) : Prop :=
  ∃ v : V, s ≤ makerDeg M v ∧ breakerDeg B v = 0

/-- Immediate shutout game (Maker's winning predicate), indexed by remaining free-edge fuel `k`
and turn (`true` = Maker to move, `false` = Breaker to move). The shutout condition is checked
immediately, including immediately after Maker's move. -/
def MakerWinsImmAux (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ℕ → Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | 0, _, M, B => HasShutout (V := V) s M B
  | k + 1, true, M, B =>
      HasShutout (V := V) s M B ∨
        ∃ e ∈ freeEdges G M B, MakerWinsImmAux G s k false (insert e M) B
  | k + 1, false, M, B =>
      HasShutout (V := V) s M B ∨
        ∀ f ∈ freeEdges G M B, MakerWinsImmAux G s k true M (insert f B)

/-- Positive existential-universal winning predicate for Breaker in the immediate shutout game. -/
def BreakerWinsImmAux (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ℕ → Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | 0, _, M, B => ¬ HasShutout (V := V) s M B
  | k + 1, true, M, B =>
      ¬ HasShutout (V := V) s M B ∧
        ∀ e ∈ freeEdges G M B, BreakerWinsImmAux G s k false (insert e M) B
  | k + 1, false, M, B =>
      ¬ HasShutout (V := V) s M B ∧
        ∃ f ∈ freeEdges G M B, BreakerWinsImmAux G s k true M (insert f B)

/-- Free `s`-star game (Cioba–Savvas Definition 2.2 and §2): Maker's win is checked after
Breaker's reply (or when the board is exhausted and Breaker has no reply). -/
def MakerWinsFreeStarAux (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ℕ → Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | 0, _, M, B => HasShutout (V := V) s M B
  | k + 1, true, M, B =>
      HasShutout (V := V) s M B ∨
        ∃ e ∈ freeEdges G M B, MakerWinsFreeStarAux G s k false (insert e M) B
  | k + 1, false, M, B =>
      ∀ f ∈ freeEdges G M B, MakerWinsFreeStarAux G s k true M (insert f B)

/-- Positive existential-universal winning predicate for Breaker in the free `s`-star game. -/
def BreakerWinsFreeStarAux (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ℕ → Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | 0, _, M, B => ¬ HasShutout (V := V) s M B
  | k + 1, true, M, B =>
      ¬ HasShutout (V := V) s M B ∧
        ∀ e ∈ freeEdges G M B, BreakerWinsFreeStarAux G s k false (insert e M) B
  | k + 1, false, M, B =>
      ∃ f ∈ freeEdges G M B, BreakerWinsFreeStarAux G s k true M (insert f B)

/-- Maker has a winning strategy in the immediate `s`-shutout game on `G` (Maker moves first). -/
def MakerWinsImmediate (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : Prop :=
  MakerWinsImmAux G s #G.edgeFinset true ∅ ∅

/-- Breaker has a winning strategy in the immediate `s`-shutout game on `G`. -/
def BreakerWinsImmediate (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : Prop :=
  BreakerWinsImmAux G s #G.edgeFinset true ∅ ∅

/-- Maker has a winning strategy for a free `s`-star on `G` (checked after Breaker's reply). -/
def MakerWinsFreeStar (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : Prop :=
  MakerWinsFreeStarAux G s #G.edgeFinset true ∅ ∅

/-- Breaker has a winning strategy preventing a free `s`-star on `G`. -/
def BreakerWinsFreeStar (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : Prop :=
  BreakerWinsFreeStarAux G s #G.edgeFinset true ∅ ∅

lemma validBoard_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    ValidBoard G ∅ ∅ := by
  let _ := ‹DecidableEq V›
  simp [ValidBoard]

private lemma freeEdges_insert_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {M B : Finset (Sym2 V)} {e : Sym2 V} :
    freeEdges G (insert e M) B = (freeEdges G M B).erase e := by
  ext x
  simp only [freeEdges, mem_sdiff, mem_union, mem_insert, mem_erase, ne_eq]
  tauto

private lemma freeEdges_insert_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {M B : Finset (Sym2 V)} {f : Sym2 V} :
    freeEdges G M (insert f B) = (freeEdges G M B).erase f := by
  ext x
  simp only [freeEdges, mem_sdiff, mem_union, mem_insert, mem_erase, ne_eq]
  tauto

lemma validBoard_insert_maker {G : SimpleGraph V} [DecidableRel G.Adj]
    {M B : Finset (Sym2 V)} {e : Sym2 V}
    (h : ValidBoard G M B) (he : e ∈ freeEdges G M B) :
    ValidBoard G (insert e M) B ∧
      #(freeEdges G (insert e M) B) + 1 = #(freeEdges G M B) := by
  have he' := he
  simp only [freeEdges, mem_sdiff, mem_union, not_or] at he'
  refine ⟨⟨insert_subset_iff.mpr ⟨he'.1, h.1⟩, h.2.1,
    disjoint_insert_left.mpr ⟨he'.2.2, h.2.2⟩⟩, ?_⟩
  rw [freeEdges_insert_left, card_erase_add_one he]

lemma validBoard_insert_breaker {G : SimpleGraph V} [DecidableRel G.Adj]
    {M B : Finset (Sym2 V)} {f : Sym2 V}
    (h : ValidBoard G M B) (hf : f ∈ freeEdges G M B) :
    ValidBoard G M (insert f B) ∧
      #(freeEdges G M (insert f B)) + 1 = #(freeEdges G M B) := by
  have hf' := hf
  simp only [freeEdges, mem_sdiff, mem_union, not_or] at hf'
  refine ⟨⟨h.1, insert_subset_iff.mpr ⟨hf'.1, h.2.1⟩,
    disjoint_insert_right.mpr ⟨hf'.2.1, h.2.2⟩⟩, ?_⟩
  rw [freeEdges_insert_right, card_erase_add_one hf]

private lemma card_filter_edgeFinset_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]

lemma incident_degree_partition {G : SimpleGraph V} [DecidableRel G.Adj]
    {M B : Finset (Sym2 V)} (h : ValidBoard G M B) (v : V) :
    makerDeg M v + breakerDeg B v + #{e ∈ freeEdges G M B | v ∈ e} = G.degree v := by
  have hMB : Disjoint (M.filter (v ∈ ·)) (B.filter (v ∈ ·)) :=
    h.2.2.mono (filter_subset _ _) (filter_subset _ _)
  have hMBF : Disjoint ((M ∪ B).filter (v ∈ ·)) ((freeEdges G M B).filter (v ∈ ·)) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right
  have hunion1 : (M ∪ B).filter (v ∈ ·) = M.filter (v ∈ ·) ∪ B.filter (v ∈ ·) :=
    filter_union _ _ _
  have hunion2 : (M ∪ B) ∪ freeEdges G M B = G.edgeFinset := by
    rw [freeEdges, union_sdiff_of_subset (union_subset h.1 h.2.1)]
  have hunion3 : G.edgeFinset.filter (v ∈ ·) =
      (M ∪ B).filter (v ∈ ·) ∪ (freeEdges G M B).filter (v ∈ ·) := by
    rw [← filter_union, hunion2]
  rw [makerDeg, breakerDeg, ← card_union_of_disjoint hMB, ← hunion1,
    ← card_union_of_disjoint hMBF, ← hunion3, card_filter_edgeFinset_eq_degree]

private lemma card_filter_insert {S : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ S) (v : V) :
    #{x ∈ insert e S | v ∈ x} = #{x ∈ S | v ∈ x} + if v ∈ e then 1 else 0 := by
  let _ := ‹Fintype V›
  by_cases hv : v ∈ e
  · simp [filter_insert, hv, card_insert_of_notMem, he]
  · simp [filter_insert, hv]

lemma makerDeg_insert {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M) (v : V) :
    makerDeg (insert e M) v = makerDeg M v + if v ∈ e then 1 else 0 :=
  card_filter_insert he v

lemma breakerDeg_insert {B : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∉ B) (v : V) :
    breakerDeg (insert f B) v = breakerDeg B v + if v ∈ f then 1 else 0 :=
  card_filter_insert hf v

lemma breakerWinsImmAux_iff_not_makerWinsImmAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k : ℕ) (turn : Bool) (M B : Finset (Sym2 V)) :
    BreakerWinsImmAux G s k turn M B ↔ ¬ MakerWinsImmAux G s k turn M B := by
  induction k generalizing turn M B with
  | zero =>
    simp [BreakerWinsImmAux, MakerWinsImmAux]
  | succ k ih =>
    cases turn
    · simp only [BreakerWinsImmAux, MakerWinsImmAux, ih, not_or, not_forall]
      tauto
    · simp only [BreakerWinsImmAux, MakerWinsImmAux, ih, not_or, not_exists, not_and]

theorem breakerWinsImmediate_iff_not_makerWinsImmediate (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) :
    BreakerWinsImmediate G s ↔ ¬ MakerWinsImmediate G s :=
  breakerWinsImmAux_iff_not_makerWinsImmAux G s #G.edgeFinset true ∅ ∅

lemma breakerWinsFreeStarAux_iff_not_makerWinsFreeStarAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k : ℕ) (turn : Bool) (M B : Finset (Sym2 V)) :
    BreakerWinsFreeStarAux G s k turn M B ↔ ¬ MakerWinsFreeStarAux G s k turn M B := by
  induction k generalizing turn M B with
  | zero =>
    simp [BreakerWinsFreeStarAux, MakerWinsFreeStarAux]
  | succ k ih =>
    cases turn
    · simp only [BreakerWinsFreeStarAux, MakerWinsFreeStarAux, ih, not_forall]
      tauto
    · simp only [BreakerWinsFreeStarAux, MakerWinsFreeStarAux, ih, not_or, not_exists, not_and]

theorem breakerWinsFreeStar_iff_not_makerWinsFreeStar (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) :
    BreakerWinsFreeStar G s ↔ ¬ MakerWinsFreeStar G s :=
  breakerWinsFreeStarAux_iff_not_makerWinsFreeStarAux G s #G.edgeFinset true ∅ ∅

lemma makerWinsFreeStarAux_imp_makerWinsImmAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k : ℕ) (turn : Bool) (M B : Finset (Sym2 V)) :
    MakerWinsFreeStarAux G s k turn M B → MakerWinsImmAux G s k turn M B := by
  induction k generalizing turn M B with
  | zero =>
    exact id
  | succ k ih =>
    cases turn
    · intro h
      exact Or.inr (fun f hf => ih true M (insert f B) (h f hf))
    · rintro (h | ⟨e, he, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, ih false (insert e M) B h'⟩

theorem makerWinsFreeStar_imp_makerWinsImmediate (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) :
    MakerWinsFreeStar G s → MakerWinsImmediate G s :=
  makerWinsFreeStarAux_imp_makerWinsImmAux G s #G.edgeFinset true ∅ ∅

theorem breakerWinsImmediate_imp_breakerWinsFreeStar (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) :
    BreakerWinsImmediate G s → BreakerWinsFreeStar G s := by
  rw [breakerWinsImmediate_iff_not_makerWinsImmediate,
    breakerWinsFreeStar_iff_not_makerWinsFreeStar]
  exact mt (makerWinsFreeStar_imp_makerWinsImmediate G s)

end GameDefs

section IsoAndShutoutNumbers

private def sym2Equiv {V W : Type*} (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by
    induction x using Sym2.ind with
    | _ a b => simp
  right_inv x := by
    induction x using Sym2.ind with
    | _ a b => simp

private lemma sym2Equiv_apply {V W : Type*} (e : V ≃ W) (x : Sym2 V) :
    sym2Equiv e x = Sym2.map e x := rfl

private def mapEdges {V W : Type*} (e : V ≃ W) (S : Finset (Sym2 V)) : Finset (Sym2 W) :=
  S.map (sym2Equiv e).toEmbedding

private lemma mem_mapEdges_iff {V W : Type*} (e : V ≃ W) {S : Finset (Sym2 V)} {x : Sym2 V} :
    sym2Equiv e x ∈ mapEdges e S ↔ x ∈ S := by
  simp [mapEdges]

private lemma mem_sym2Equiv_iff {V W : Type*} (e : V ≃ W) (v : V) (x : Sym2 V) :
    e v ∈ sym2Equiv e x ↔ v ∈ x := by
  induction x using Sym2.ind with
  | _ a b => simp [sym2Equiv_apply]

private lemma mapEdges_edgeFinset {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    mapEdges φ.toEquiv G.edgeFinset = H.edgeFinset := by
  ext y
  obtain ⟨x, rfl⟩ := (sym2Equiv φ.toEquiv).surjective y
  rw [mem_mapEdges_iff]
  induction x using Sym2.ind with
  | _ a b =>
    simp [sym2Equiv_apply, φ.map_adj_iff]

private lemma mapEdges_freeEdges {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (M B : Finset (Sym2 V)) :
    mapEdges φ.toEquiv (freeEdges G M B) =
      freeEdges H (mapEdges φ.toEquiv M) (mapEdges φ.toEquiv B) := by
  ext y
  obtain ⟨x, rfl⟩ := (sym2Equiv φ.toEquiv).surjective y
  simp [freeEdges, mapEdges, ← mapEdges_edgeFinset φ]

private lemma deg_mapEdges {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (S : Finset (Sym2 V)) (v : V) :
    #{y ∈ mapEdges e S | e v ∈ y} = #{x ∈ S | v ∈ x} := by
  rw [mapEdges, filter_map, card_map]
  congr 1
  ext x
  simp [mem_sym2Equiv_iff]

private lemma hasShutout_mapEdges {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (s : ℕ) (M B : Finset (Sym2 V)) :
    HasShutout s (mapEdges e M) (mapEdges e B) ↔ HasShutout s M B := by
  constructor
  · rintro ⟨w, hwM, hwB⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    refine ⟨v, ?_, ?_⟩
    · simpa [makerDeg, deg_mapEdges] using hwM
    · simpa [breakerDeg, deg_mapEdges] using hwB
  · rintro ⟨v, hvM, hvB⟩
    refine ⟨e v, ?_, ?_⟩
    · simpa [makerDeg, deg_mapEdges] using hvM
    · simpa [breakerDeg, deg_mapEdges] using hvB

private lemma makerWinsImmAux_iso_iff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (s k : ℕ) (turn : Bool) (M B : Finset (Sym2 V)) :
    MakerWinsImmAux G s k turn M B ↔
      MakerWinsImmAux H s k turn (mapEdges φ.toEquiv M) (mapEdges φ.toEquiv B) := by
  induction k generalizing turn M B with
  | zero =>
    simpa [MakerWinsImmAux] using (hasShutout_mapEdges φ.toEquiv s M B).symm
  | succ k ih =>
    cases turn
    · simp only [MakerWinsImmAux, ← mapEdges_freeEdges φ]
      refine or_congr (hasShutout_mapEdges φ.toEquiv s M B).symm ?_
      constructor
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        have hx' := (ih true M (insert x B)).mp (h x hx)
        simpa [mapEdges, map_insert] using hx'
      · intro h x hx
        have hy : sym2Equiv φ.toEquiv x ∈ mapEdges φ.toEquiv (freeEdges G M B) :=
          (mem_mapEdges_iff φ.toEquiv).mpr hx
        have hx' := h _ hy
        rw [ih true M (insert x B)]
        simpa [mapEdges, map_insert] using hx'
    · simp only [MakerWinsImmAux, ← mapEdges_freeEdges φ]
      refine or_congr (hasShutout_mapEdges φ.toEquiv s M B).symm ?_
      constructor
      · rintro ⟨x, hx, h⟩
        refine ⟨sym2Equiv φ.toEquiv x, (mem_mapEdges_iff φ.toEquiv).mpr hx, ?_⟩
        simpa [mapEdges, map_insert] using (ih false (insert x M) B).mp h
      · rintro ⟨y, hy, h⟩
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        refine ⟨x, hx, ?_⟩
        rw [ih false (insert x M) B]
        simpa [mapEdges, map_insert] using h

private lemma makerWinsFreeStarAux_iso_iff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (s k : ℕ) (turn : Bool) (M B : Finset (Sym2 V)) :
    MakerWinsFreeStarAux G s k turn M B ↔
      MakerWinsFreeStarAux H s k turn (mapEdges φ.toEquiv M) (mapEdges φ.toEquiv B) := by
  induction k generalizing turn M B with
  | zero =>
    simpa [MakerWinsFreeStarAux] using (hasShutout_mapEdges φ.toEquiv s M B).symm
  | succ k ih =>
    cases turn
    · simp only [MakerWinsFreeStarAux, ← mapEdges_freeEdges φ]
      constructor
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        have hx' := (ih true M (insert x B)).mp (h x hx)
        simpa [mapEdges, map_insert] using hx'
      · intro h x hx
        have hy : sym2Equiv φ.toEquiv x ∈ mapEdges φ.toEquiv (freeEdges G M B) :=
          (mem_mapEdges_iff φ.toEquiv).mpr hx
        have hx' := h _ hy
        rw [ih true M (insert x B)]
        simpa [mapEdges, map_insert] using hx'
    · simp only [MakerWinsFreeStarAux, ← mapEdges_freeEdges φ]
      refine or_congr (hasShutout_mapEdges φ.toEquiv s M B).symm ?_
      constructor
      · rintro ⟨x, hx, h⟩
        refine ⟨sym2Equiv φ.toEquiv x, (mem_mapEdges_iff φ.toEquiv).mpr hx, ?_⟩
        simpa [mapEdges, map_insert] using (ih false (insert x M) B).mp h
      · rintro ⟨y, hy, h⟩
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        refine ⟨x, hx, ?_⟩
        rw [ih false (insert x M) B]
        simpa [mapEdges, map_insert] using h

lemma makerWinsImmediate_iso_iff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (s : ℕ) :
    MakerWinsImmediate G s ↔ MakerWinsImmediate H s := by
  have hcard : #G.edgeFinset = #H.edgeFinset := by
    rw [← mapEdges_edgeFinset φ, mapEdges, card_map]
  simpa [MakerWinsImmediate, hcard, mapEdges] using
    makerWinsImmAux_iso_iff φ s #G.edgeFinset true ∅ ∅

lemma makerWinsFreeStar_iso_iff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (s : ℕ) :
    MakerWinsFreeStar G s ↔ MakerWinsFreeStar H s := by
  have hcard : #G.edgeFinset = #H.edgeFinset := by
    rw [← mapEdges_edgeFinset φ, mapEdges, card_map]
  simpa [MakerWinsFreeStar, hcard, mapEdges] using
    makerWinsFreeStarAux_iso_iff φ s #G.edgeFinset true ∅ ∅

/-- The set of maximum degrees of finite simple graphs on which Maker forces
an immediate `s`-shutout. -/
def ImmediateWinningDegrees (s : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = d ∧ MakerWinsImmediate G s}

/-- The set of maximum degrees of finite simple graphs on which Maker forces
a free `s`-star. -/
def FreeStarWinningDegrees (s : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = d ∧ MakerWinsFreeStar G s}

/-- Immediate shutout number `τ(s) ∈ ℕ∞`: least maximum degree of a finite simple graph
on which Maker can force an immediate `s`-shutout. -/
noncomputable def tau (s : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' ImmediateWinningDegrees s)

/-- Free-star shutout number `σ(s) ∈ ℕ∞` (Cioba–Savvas Definition 2.2): least maximum degree
of a finite simple graph on which Maker can force a free `s`-star. -/
noncomputable def sigma (s : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' FreeStarWinningDegrees s)

/-- `ℕ`-valued infimum for `τ(s)` (matches `tau s` whenever `ImmediateWinningDegrees s` is nonempty). -/
noncomputable def tauNat (s : ℕ) : ℕ :=
  sInf (ImmediateWinningDegrees s)

/-- `ℕ`-valued infimum for `σ(s)` (matches `sigma s` whenever `FreeStarWinningDegrees s` is nonempty). -/
noncomputable def sigmaNat (s : ℕ) : ℕ :=
  sInf (FreeStarWinningDegrees s)

lemma freeStarWinningDegrees_subset_immediateWinningDegrees (s : ℕ) :
    FreeStarWinningDegrees s ⊆ ImmediateWinningDegrees s := by
  rintro d ⟨n, G, inst, hdeg, hwin⟩
  exact ⟨n, G, inst, hdeg, makerWinsFreeStar_imp_makerWinsImmediate G s hwin⟩

theorem tau_le_sigma (s : ℕ) : tau s ≤ sigma s := by
  apply sInf_le_sInf
  exact Set.image_mono (freeStarWinningDegrees_subset_immediateWinningDegrees s)

theorem tauNat_le_sigmaNat {s : ℕ} (hne : (FreeStarWinningDegrees s).Nonempty) :
    tauNat s ≤ sigmaNat s := by
  exact Nat.sInf_le (freeStarWinningDegrees_subset_immediateWinningDegrees s (Nat.sInf_mem hne))

end IsoAndShutoutNumbers

section RiskRegionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All independent subsets of `U` in `G`. -/
def indepSubsets (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun I => G.IsIndepSet (I : Set V))

/-- The multivariate independence polynomial `Q_U(z) = ∑_{I ⊆ U indep.} (-1)^|I| ∏_{v ∈ I} z_v`. -/
noncomputable def indepPoly (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (z : V → ℝ) : ℝ :=
  ∑ I ∈ indepSubsets G U, (-1 : ℝ) ^ #I * ∏ v ∈ I, z v

/-- The local Shearer risk region `ℛ(G)`: nonnegative vertex vectors `z` with `Q_U(z) > 0`
for every `U ⊆ V`. -/
def InRiskRegion (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) : Prop :=
  (∀ v, 0 ≤ z v) ∧ ∀ U : Finset V, 0 < indepPoly G U z

/-- Restriction of the risk region to a vertex subset `A ⊆ V`: nonnegative on `A` and
`Q_U(z) > 0` for every `U ⊆ A`. -/
def InRiskRegionOn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (z : V → ℝ) : Prop :=
  (∀ v ∈ A, 0 ≤ z v) ∧ ∀ U : Finset V, U ⊆ A → 0 < indepPoly G U z

/-- The deletion ratio `R_v(U) = Q_{U \ N(v)}(z) / Q_U(z)`. -/
noncomputable def riskRatio (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ)
    (v : V) (U : Finset V) : ℝ :=
  indepPoly G (U \ G.neighborFinset v) z / indepPoly G U z

lemma indepPoly_empty (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) :
    indepPoly G ∅ z = 1 := by
  let _ := ‹Fintype V›
  have hsub : indepSubsets G ∅ = {∅} := by
    ext I
    simp only [indepSubsets, mem_filter, mem_powerset, subset_empty, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by simp [h, SimpleGraph.IsIndepSet]⟩⟩
  simp [indepPoly, hsub]

lemma indepPoly_congr {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    {z z' : V → ℝ} (h : ∀ u ∈ U, z u = z' u) :
    indepPoly G U z = indepPoly G U z' := by
  let _ := ‹Fintype V›
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIU : I ⊆ U := by
    simp only [indepSubsets, mem_filter, mem_powerset] at hI
    exact hI.1
  congr 1
  exact Finset.prod_congr rfl fun v hv => h v (hIU hv)

lemma inRiskRegionOn_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} (hz : InRiskRegion G z) (A : Finset V) :
    InRiskRegionOn G A z := by
  let _ := ‹Fintype V›
  exact ⟨fun v _ => hz.1 v, fun U _ => hz.2 U⟩

private lemma indepPoly_induce_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (z : V → ℝ) (U' : Finset (A : Set V)) :
    indepPoly (G.induce (A : Set V)) U' (fun x => z x.val) =
      indepPoly G (U'.map ⟨Subtype.val, Subtype.val_injective⟩) z := by
  classical
  let _ := ‹Fintype V›
  let ι : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (indepSubsets (G.induce (A : Set V)) U').map
      ⟨fun I' => I'.map ι, Finset.map_injective ι⟩ = indepSubsets G (U'.map ι) := by
    ext I
    simp only [indepSubsets, mem_map, mem_filter, mem_powerset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨I', ⟨hI'U, hI'ind⟩, rfl⟩
      refine ⟨Finset.map_subset_map.mpr hI'U, ?_⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, mem_coe, ι, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hI'ind hx' hy' (fun h => hxy (congrArg Subtype.val h))
    · rintro ⟨hIU, hIind⟩
      refine ⟨I.subtype (· ∈ A), ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        simp only [mem_subtype] at hx
        have hx' := hIU hx
        simpa [ι] using hx'
      · intro x hx y hy hxy
        simp only [mem_coe, mem_subtype] at hx hy
        exact hIind hx hy (fun h => hxy (Subtype.ext h))
      · ext v
        simp only [mem_map, mem_subtype, ι, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hv
          obtain ⟨x, _, hxv⟩ := mem_map.mp (hIU hv)
          dsimp [ι] at hxv
          exact ⟨x, hxv ▸ hv, hxv⟩
  rw [indepPoly, indepPoly, ← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun I' _ => ?_
  simp [ι]

lemma inRiskRegionOn_iff_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (z : V → ℝ) :
    InRiskRegionOn G A z ↔ InRiskRegion (G.induce (A : Set V)) (fun x => z x.val) := by
  let ι : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · rintro ⟨hnonneg, hpos⟩
    refine ⟨fun x => hnonneg x.val x.2, fun U' => ?_⟩
    rw [indepPoly_induce_eq]
    apply hpos
    intro v hv
    rcases mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2
  · rintro ⟨hnonneg, hpos⟩
    refine ⟨fun v hv => hnonneg ⟨v, hv⟩, fun U hUA => ?_⟩
    have hU : U = (U.subtype (· ∈ A)).map ι := by
      ext v
      simp only [mem_map, mem_subtype, ι, Function.Embedding.coeFn_mk]
      exact ⟨fun hv => ⟨⟨v, hUA hv⟩, hv, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
    rw [hU, ← indepPoly_induce_eq]
    exact hpos (U.subtype (· ∈ A))

end RiskRegionDefs

end Conjectures.CiobaSavvasShutout
-- from Conjectures.CiobaSavvasShutoutRiskRegion.lean

/-!
# Cioba–Savvas Shutout Number Conjecture — Local Risk Region Machinery

Self-contained proofs of the Shearer / Chen–Chen–Yang local risk region facts:
- Deletion recurrence `Q_{U ∪ {v}}(z) = Q_U(z) - z_v Q_{U \ N(v)}(z)`;
- Fact 1 (Initialization): `0 < x < 1` and `0 ≤ z_v ≤ x (1 - x)^D` implies `z ∈ ℛ(G)`;
- Monotonicity of the ratio `R_v(U) = Q_{U \ N(v)}(z) / Q_U(z)` in `U`;
- Fact 2 (Clique test): exact linear characterization `∑_{c ∈ C} z_c R_c(A) < 1` on a clique `C`,
  plus coordinatewise downward monotonicity and two-endpoint virtual reply averaging.
-/

open Finset
open scoped BigOperators

namespace Conjectures.CiobaSavvasShutout

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isIndepSet_insert_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} {v : V} (hv : v ∉ I) :
    G.IsIndepSet (insert v I : Set V) ↔
      G.IsIndepSet (I : Set V) ∧ Disjoint I (G.neighborFinset v) := by
  let _ := ‹DecidableEq V›
  constructor
  · intro h
    refine ⟨h.mono (Set.subset_insert v (I : Set V)), ?_⟩
    rw [Finset.disjoint_left]
    intro u hu hnu
    have hvu : v ≠ u := fun hEq => hv (hEq ▸ hu)
    exact h (Set.mem_insert v (I : Set V)) (Set.mem_insert_of_mem v hu) hvu
      ((G.mem_neighborFinset v u).1 hnu)
  · rintro ⟨hI, hdisj⟩ a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · intro hadj
      exact Finset.disjoint_left.1 hdisj hb ((G.mem_neighborFinset a b).2 hadj)
    · intro hadj
      exact Finset.disjoint_left.1 hdisj ha ((G.mem_neighborFinset b a).2 hadj.symm)
    · exact hI ha hb hab

/-- Deletion recurrence for the multivariate independence polynomial. -/
theorem indepPoly_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {v : V} (hv : v ∉ U) (z : V → ℝ) :
    indepPoly G (insert v U) z =
      indepPoly G U z - z v * indepPoly G (U \ G.neighborFinset v) z := by
  unfold indepPoly
  rw [← Finset.sum_filter_add_sum_filter_not (indepSubsets G (insert v U)) (fun I => v ∉ I)]
  have h1 : (indepSubsets G (insert v U)).filter (fun I => v ∉ I) = indepSubsets G U := by
    ext I
    simp only [indepSubsets, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hind⟩, hvI⟩
      refine ⟨fun u hu => ?_, hind⟩
      rcases mem_insert.1 (hsub hu) with rfl | huU
      · exact (hvI hu).elim
      · exact huU
    · rintro ⟨hsub, hind⟩
      exact ⟨⟨hsub.trans (subset_insert v U), hind⟩, fun hvI => hv (hsub hvI)⟩
  have h2 : ∑ I ∈ (indepSubsets G (insert v U)).filter (fun I => ¬ v ∉ I),
      (-1 : ℝ) ^ #I * ∏ u ∈ I, z u =
      -(z v * ∑ I ∈ indepSubsets G (U \ G.neighborFinset v),
        (-1 : ℝ) ^ #I * ∏ u ∈ I, z u) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun I _ => insert v I) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [indepSubsets, mem_filter, mem_powerset, not_not] at hI ⊢
      rcases hI with ⟨hsub, hind⟩
      have hIU : I ⊆ U := hsub.trans sdiff_subset
      have hvI : v ∉ I := fun h => hv (hIU h)
      have hdisj : Disjoint I (G.neighborFinset v) :=
        Finset.disjoint_left.2 fun u hu hnu => (mem_sdiff.1 (hsub hu)).2 hnu
      refine ⟨⟨insert_subset_insert v hIU, ?_⟩, mem_insert_self v I⟩
      rw [coe_insert]
      exact (isIndepSet_insert_iff hvI).2 ⟨hind, hdisj⟩
    · intro I₁ hI₁ I₂ hI₂ hEq
      simp only [indepSubsets, mem_filter, mem_powerset] at hI₁ hI₂
      have hv1 : v ∉ I₁ := fun h => hv (hI₁.1.trans sdiff_subset h)
      have hv2 : v ∉ I₂ := fun h => hv (hI₂.1.trans sdiff_subset h)
      have := congrArg (fun S => S.erase v) hEq
      simpa [erase_insert hv1, erase_insert hv2] using this
    · intro J hJ
      simp only [indepSubsets, mem_filter, mem_powerset, not_not] at hJ
      rcases hJ with ⟨⟨hsub, hind⟩, hvJ⟩
      refine ⟨J.erase v, ?_, insert_erase hvJ⟩
      simp only [indepSubsets, mem_filter, mem_powerset]
      have hvE : v ∉ J.erase v := notMem_erase v J
      have hind' : G.IsIndepSet (insert v (J.erase v : Set V)) := by
        rw [← coe_insert, insert_erase hvJ]
        exact hind
      rcases (isIndepSet_insert_iff hvE).1 hind' with ⟨hindE, hdisjE⟩
      refine ⟨fun u hu => ?_, hindE⟩
      have huJ : u ∈ J := mem_of_mem_erase hu
      have huv : u ≠ v := ne_of_mem_erase hu
      have huU : u ∈ U := by
        rcases mem_insert.1 (hsub huJ) with rfl | huU
        · exact (huv rfl).elim
        · exact huU
      exact mem_sdiff.2 ⟨huU, Finset.disjoint_left.1 hdisjE hu⟩
    · intro I hI
      simp only [indepSubsets, mem_filter, mem_powerset] at hI
      have hvI : v ∉ I := fun h => hv (hI.1.trans sdiff_subset h)
      rw [card_insert_of_notMem hvI, prod_insert hvI, pow_succ]
      ring
  rw [h1, h2]
  ring

lemma indepPoly_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (z : V → ℝ) :
    indepPoly G {v} z = 1 - z v := by
  have hv : v ∉ (∅ : Finset V) := notMem_empty v
  have h := indepPoly_insert G hv z
  simp only [insert_empty_eq, empty_sdiff, indepPoly_empty, mul_one] at h
  exact h

theorem coord_lt_one_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} (hz : InRiskRegion G z) (v : V) :
    z v < 1 := by
  have hpos := hz.2 {v}
  rw [indepPoly_singleton] at hpos
  linarith

omit [Fintype V] in
private lemma indepPoly_sdiff_lower_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} {x : ℝ} (hx : 0 ≤ 1 - x) {U : Finset V}
    (hstep : ∀ S : Finset V, S ⊆ U → ∀ w ∈ U, w ∉ S →
      (1 - x) * indepPoly G S z ≤ indepPoly G (insert w S) z) :
    ∀ T : Finset V, T ⊆ U → (1 - x) ^ #T * indepPoly G (U \ T) z ≤ indepPoly G U z := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert w T hw ih =>
    intro hsub
    have hwU : w ∈ U := hsub (mem_insert_self w T)
    have hTU : T ⊆ U := (subset_insert w T).trans hsub
    have hEq : U \ T = insert w (U \ insert w T) := by
      ext u
      simp only [mem_sdiff, mem_insert]
      by_cases huw : u = w
      · subst huw; simp [hwU, hw]
      · simp [huw]
    have hwS : w ∉ U \ insert w T := by simp
    have hle1 : (1 - x) * indepPoly G (U \ insert w T) z ≤ indepPoly G (U \ T) z := by
      rw [hEq]
      exact hstep (U \ insert w T) sdiff_subset w hwU hwS
    have hle2 : (1 - x) ^ #T * ((1 - x) * indepPoly G (U \ insert w T) z) ≤
        (1 - x) ^ #T * indepPoly G (U \ T) z :=
      mul_le_mul_of_nonneg_left hle1 (pow_nonneg hx #T)
    have hpow : (1 - x) ^ #(insert w T) * indepPoly G (U \ insert w T) z =
        (1 - x) ^ #T * ((1 - x) * indepPoly G (U \ insert w T) z) := by
      rw [card_insert_of_notMem hw, pow_succ]
      ring
    rw [hpow]
    exact hle2.trans (ih hTU)

lemma indepPoly_sdiff_lower {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} {x : ℝ} (hx : 0 ≤ 1 - x) {U W : Finset V}
    (hstep : ∀ S : Finset V, S ⊆ U → ∀ w ∈ U, w ∉ S →
      (1 - x) * indepPoly G S z ≤ indepPoly G (insert w S) z) :
    (1 - x) ^ #(U ∩ W) * indepPoly G (U \ W) z ≤ indepPoly G U z := by
  let _ := ‹Fintype V›
  have h := indepPoly_sdiff_lower_aux hx hstep (U ∩ W) inter_subset_left
  have hsdiff : U \ (U ∩ W) = U \ W := by
    ext u
    simp
  rwa [hsdiff] at h

/-- Fact 1 (Initialization): if `0 < x < 1` and `0 ≤ z_v ≤ x (1 - x)^D` for every vertex `v`
with `G.degree v ≤ D`, then `z ∈ ℛ(G)`. -/
theorem inRiskRegion_of_le_init {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hdeg : ∀ v : V, G.degree v ≤ D)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {z : V → ℝ} (hz0 : ∀ v : V, 0 ≤ z v) (hzle : ∀ v : V, z v ≤ x * (1 - x) ^ D) :
    InRiskRegion G z := by
  have hxpos : 0 < 1 - x := by linarith
  have hxle1 : 1 - x ≤ 1 := by linarith
  have hmain : ∀ n : ℕ, ∀ U : Finset V, #U = n →
      0 < indepPoly G U z ∧
        ∀ v, v ∉ U → (1 - x) * indepPoly G U z ≤ indepPoly G (insert v U) z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hcard
      have hposU : 0 < indepPoly G U z := by
        rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · rw [indepPoly_empty]; exact zero_lt_one
        · have hlt : #(U.erase u) < n := by
            rw [← hcard]
            exact card_erase_lt_of_mem hu
          have ⟨hposE, hstepE⟩ := ih #(U.erase u) hlt (U.erase u) rfl
          have h1 := hstepE u (notMem_erase u U)
          rw [insert_erase hu] at h1
          exact lt_of_lt_of_le (mul_pos hxpos hposE) h1
      refine ⟨hposU, ?_⟩
      intro v hv
      rw [indepPoly_insert G hv z]
      have hstepU : ∀ S : Finset V, S ⊆ U → ∀ w ∈ U, w ∉ S →
          (1 - x) * indepPoly G S z ≤ indepPoly G (insert w S) z := by
        intro S hSU w hwU hwS
        have hlt : #S < n := by
          rw [← hcard]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSU, fun hEq => hwS (hEq ▸ hwU)⟩)
        exact (ih #S hlt S rfl).2 w hwS
      have hsdiff := indepPoly_sdiff_lower hxpos.le (W := G.neighborFinset v) hstepU
      have hposSdiff : 0 ≤ indepPoly G (U \ G.neighborFinset v) z := by
        by_cases hEq : U \ G.neighborFinset v = U
        · rw [hEq]; exact hposU.le
        · have hlt : #(U \ G.neighborFinset v) < n := by
            rw [← hcard]
            exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, hEq⟩)
          exact (ih _ hlt _ rfl).1.le
      have hcardN : #(U ∩ G.neighborFinset v) ≤ D := by
        calc #(U ∩ G.neighborFinset v) ≤ #(G.neighborFinset v) := card_le_card inter_subset_right
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ D := hdeg v
      have hpow : (1 - x) ^ D ≤ (1 - x) ^ #(U ∩ G.neighborFinset v) :=
        pow_le_pow_of_le_one hxpos.le hxle1 hcardN
      have hzv : z v * indepPoly G (U \ G.neighborFinset v) z ≤ x * indepPoly G U z := by
        calc z v * indepPoly G (U \ G.neighborFinset v) z
            ≤ (x * (1 - x) ^ D) * indepPoly G (U \ G.neighborFinset v) z :=
              mul_le_mul_of_nonneg_right (hzle v) hposSdiff
          _ = x * ((1 - x) ^ D * indepPoly G (U \ G.neighborFinset v) z) := by ring
          _ ≤ x * ((1 - x) ^ #(U ∩ G.neighborFinset v) *
                indepPoly G (U \ G.neighborFinset v) z) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hposSdiff) hx0.le
          _ ≤ x * indepPoly G U z := mul_le_mul_of_nonneg_left hsdiff hx0.le
      linarith
  exact ⟨hz0, fun U => (hmain #U U rfl).1⟩

lemma riskRatio_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {A U : Finset V} {z : V → ℝ} (hA : InRiskRegionOn G A z) (hU : U ⊆ A) (v : V) :
    0 < riskRatio G z v U := by
  unfold riskRatio
  exact div_pos (hA.2 _ (sdiff_subset.trans hU)) (hA.2 _ hU)

lemma riskRatio_insert_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {A U : Finset V} {z : V → ℝ} (hA : InRiskRegionOn G A z)
    {w v : V} (hwA : w ∈ A) (hwU : w ∉ U) (hU : U ⊆ A) (hadj : G.Adj v w) :
    riskRatio G z v U ≤ riskRatio G z v (insert w U) := by
  unfold riskRatio
  have hwN : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 hadj
  have hnum : (insert w U) \ G.neighborFinset v = U \ G.neighborFinset v := by
    ext u
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hu, huN⟩
      · exact (huN hwN).elim
      · exact ⟨hu, huN⟩
    · rintro ⟨hu, huN⟩
      exact ⟨Or.inr hu, huN⟩
  rw [hnum]
  have hposNum : 0 ≤ indepPoly G (U \ G.neighborFinset v) z :=
    (hA.2 _ (sdiff_subset.trans hU)).le
  have hposIns : 0 < indepPoly G (insert w U) z :=
    hA.2 _ (insert_subset hwA hU)
  have hdenom : indepPoly G (insert w U) z ≤ indepPoly G U z := by
    rw [indepPoly_insert G hwU z]
    have hzw : 0 ≤ z w := hA.1 w hwA
    have hposW : 0 ≤ indepPoly G (U \ G.neighborFinset w) z :=
      (hA.2 _ (sdiff_subset.trans hU)).le
    linarith [mul_nonneg hzw hposW]
  exact div_le_div_of_nonneg_left hposNum hposIns hdenom

lemma riskRatio_insert_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {A U : Finset V} {z : V → ℝ} (hA : InRiskRegionOn G A z)
    {w v : V} (hwA : w ∈ A) (hwU : w ∉ U) (hU : U ⊆ A) (hnot : ¬ G.Adj v w) :
    riskRatio G z v (insert w U) / riskRatio G z v U =
      (1 - z w * riskRatio G z w (U \ G.neighborFinset v)) /
        (1 - z w * riskRatio G z w U) := by
  have hwN : w ∉ G.neighborFinset v := fun h => hnot ((G.mem_neighborFinset v w).1 h)
  have hset : (insert w U) \ G.neighborFinset v = insert w (U \ G.neighborFinset v) := by
    ext u
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hu, huN⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hu, huN⟩
    · rintro (rfl | ⟨hu, huN⟩)
      · exact ⟨Or.inl rfl, hwN⟩
      · exact ⟨Or.inr hu, huN⟩
  have hwUN : w ∉ U \ G.neighborFinset v := fun h => hwU (mem_sdiff.1 h).1
  have hQU : indepPoly G U z ≠ 0 := (hA.2 _ hU).ne'
  have hQUN : indepPoly G (U \ G.neighborFinset v) z ≠ 0 :=
    (hA.2 _ (sdiff_subset.trans hU)).ne'
  have hQins : indepPoly G (insert w U) z ≠ 0 := (hA.2 _ (insert_subset hwA hU)).ne'
  have hins1 : indepPoly G (insert w U) z =
      indepPoly G U z * (1 - z w * riskRatio G z w U) := by
    rw [indepPoly_insert G hwU z, riskRatio]
    field_simp [hQU]
  have hins2 : indepPoly G ((insert w U) \ G.neighborFinset v) z =
      indepPoly G (U \ G.neighborFinset v) z *
        (1 - z w * riskRatio G z w (U \ G.neighborFinset v)) := by
    rw [hset, indepPoly_insert G hwUN z, riskRatio]
    field_simp [hQUN]
  have hden0 : 1 - z w * riskRatio G z w U ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hins1
    exact hQins hins1
  unfold riskRatio at *
  rw [hins1, hins2]
  field_simp [hQU, hQUN, hden0]

private lemma riskRatio_mono_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {z : V → ℝ} (hA : InRiskRegionOn G A z) :
    ∀ n : ℕ, ∀ U U' : Finset V, #U' = n → U ⊆ U' → U' ⊆ A → ∀ v : V,
      riskRatio G z v U ≤ riskRatio G z v U' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U U' hcard hUU' hU'A v
    by_cases hEq : U = U'
    · subst hEq; exact le_rfl
    · have hssub : U ⊂ U' := Finset.ssubset_iff_subset_ne.2 ⟨hUU', hEq⟩
      obtain ⟨w, hwU', hwU⟩ := exists_of_ssubset hssub
      let U₁ := U'.erase w
      have hwU₁ : w ∉ U₁ := notMem_erase w U'
      have hU₁ins : insert w U₁ = U' := insert_erase hwU'
      have hU₁A : U₁ ⊆ A := (erase_subset w U').trans hU'A
      have hwA : w ∈ A := hU'A hwU'
      have hUU₁ : U ⊆ U₁ := fun u hu => mem_erase.2 ⟨fun h => hwU (h ▸ hu), hUU' hu⟩
      have hlt : #U₁ < n := by
        rw [← hcard]
        exact card_erase_lt_of_mem hwU'
      have hstep1 : riskRatio G z v U ≤ riskRatio G z v U₁ :=
        ih #U₁ hlt U U₁ rfl hUU₁ hU₁A v
      have hstep2 : riskRatio G z v U₁ ≤ riskRatio G z v (insert w U₁) := by
        by_cases hadj : G.Adj v w
        · exact riskRatio_insert_of_adj hA hwA hwU₁ hU₁A hadj
        · have hrat := riskRatio_insert_of_not_adj hA hwA hwU₁ hU₁A hadj
          have hRw : riskRatio G z w (U₁ \ G.neighborFinset v) ≤ riskRatio G z w U₁ :=
            ih #U₁ hlt (U₁ \ G.neighborFinset v) U₁ rfl sdiff_subset hU₁A w
          have hzw : 0 ≤ z w := hA.1 w hwA
          have hQU₁ : 0 < indepPoly G U₁ z := hA.2 _ hU₁A
          have hQins : 0 < indepPoly G (insert w U₁) z := hA.2 _ (hU₁ins.symm ▸ hU'A)
          have hdenPos : 0 < 1 - z w * riskRatio G z w U₁ := by
            have hEqDen : 1 - z w * riskRatio G z w U₁ =
                indepPoly G (insert w U₁) z / indepPoly G U₁ z := by
              rw [indepPoly_insert G hwU₁ z, riskRatio]
              field_simp [hQU₁.ne']
            rw [hEqDen]
            exact div_pos hQins hQU₁
          have hnumGe : 1 - z w * riskRatio G z w U₁ ≤
              1 - z w * riskRatio G z w (U₁ \ G.neighborFinset v) := by
            linarith [mul_le_mul_of_nonneg_left hRw hzw]
          have hge1 : 1 ≤ riskRatio G z v (insert w U₁) / riskRatio G z v U₁ := by
            rw [hrat]
            exact (one_le_div hdenPos).2 hnumGe
          have hRvPos : 0 < riskRatio G z v U₁ := riskRatio_pos hA hU₁A v
          exact (one_le_div hRvPos).1 hge1
      rw [← hU₁ins]
      exact hstep1.trans hstep2

/-- Monotonicity of `R_v(U)` in `U` inside a positive region `A`. -/
theorem riskRatio_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {A U U' : Finset V} {z : V → ℝ} (hA : InRiskRegionOn G A z)
    (hUU' : U ⊆ U') (hU'A : U' ⊆ A) {v : V} (hv : v ∉ U') :
    riskRatio G z v U ≤ riskRatio G z v U' := by
  have _ := hv
  exact riskRatio_mono_aux hA #U' U U' rfl hUU' hU'A v

private lemma indepPoly_clique_split_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsClique (C : Set V)) {U : Finset V} (hUC : Disjoint U C)
    (z : V → ℝ) :
    ∀ T : Finset V, T ⊆ C →
      indepPoly G (U ∪ T) z =
        indepPoly G U z - ∑ c ∈ T, z c * indepPoly G (U \ G.neighborFinset c) z := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert c T hcT ih =>
    intro hTC
    have hcC : c ∈ C := hTC (mem_insert_self c T)
    have hTsub : T ⊆ C := (subset_insert c T).trans hTC
    have hcU : c ∉ U := Finset.disjoint_right.1 hUC hcC
    have hcUT : c ∉ U ∪ T := by simp [hcU, hcT]
    have hEq1 : U ∪ insert c T = insert c (U ∪ T) := by
      ext u; simp
    have hEq2 : (U ∪ T) \ G.neighborFinset c = U \ G.neighborFinset c := by
      ext u
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨huU | huT, huN⟩
        · exact ⟨huU, huN⟩
        · have huC : u ∈ C := hTsub huT
          have hcu : c ≠ u := fun h => hcT (h ▸ huT)
          have hadj : G.Adj c u := hC hcC huC hcu
          exact (huN ((G.mem_neighborFinset c u).2 hadj)).elim
      · rintro ⟨huU, huN⟩
        exact ⟨Or.inl huU, huN⟩
    rw [hEq1, indepPoly_insert G hcUT z, hEq2, ih hTsub, sum_insert hcT]
    ring

/-- Clique expansion of the independence polynomial: an independent set meets a clique `C`
in at most one vertex. -/
theorem indepPoly_clique_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsClique (C : Set V)) (S : Finset V) (z : V → ℝ) :
    indepPoly G S z =
      indepPoly G (S \ C) z -
        ∑ c ∈ S ∩ C, z c * indepPoly G ((S \ C) \ G.neighborFinset c) z := by
  have h := indepPoly_clique_split_aux hC (disjoint_sdiff_self_left : Disjoint (S \ C) C) z
    (S ∩ C) inter_subset_right
  have hEq : (S \ C) ∪ (S ∩ C) = S := sdiff_union_inter S C
  rwa [hEq] at h

/-- Fact 2 (Clique test): fixing coordinates outside a clique `C` in `ℛ(G[V \ C])`,
a nonnegative assignment on `C` extends into `ℛ(G)` iff `∑_{c ∈ C} z_c R_c(V \ C) < 1`. -/
theorem inRiskRegion_clique_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsClique (C : Set V)) {z : V → ℝ}
    (hA : InRiskRegionOn G (Finset.univ \ C) z) (hCz : ∀ c ∈ C, 0 ≤ z c) :
    InRiskRegion G z ↔
      ∑ c ∈ C, z c * riskRatio G z c (Finset.univ \ C) < 1 := by
  have hfactor : ∀ S : Finset V,
      indepPoly G S z =
        indepPoly G (S \ C) z * (1 - ∑ c ∈ S ∩ C, z c * riskRatio G z c (S \ C)) := by
    intro S
    have hsub : S \ C ⊆ Finset.univ \ C := sdiff_subset_sdiff (subset_univ S) Subset.rfl
    have hQU : indepPoly G (S \ C) z ≠ 0 := (hA.2 _ hsub).ne'
    rw [indepPoly_clique_split hC S z, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [riskRatio]
    field_simp [hQU]
  constructor
  · intro hz
    have hpos := hz.2 Finset.univ
    rw [hfactor Finset.univ, univ_inter] at hpos
    have hQA : 0 < indepPoly G (Finset.univ \ C) z := hA.2 _ Subset.rfl
    have h1 : 0 < 1 - ∑ c ∈ C, z c * riskRatio G z c (Finset.univ \ C) :=
      (mul_pos_iff_of_pos_left hQA).1 hpos
    linarith
  · intro hsum
    refine ⟨fun v => ?_, fun S => ?_⟩
    · by_cases hv : v ∈ C
      · exact hCz v hv
      · exact hA.1 v (mem_sdiff.2 ⟨mem_univ v, hv⟩)
    · rw [hfactor S]
      have hsub : S \ C ⊆ Finset.univ \ C := sdiff_subset_sdiff (subset_univ S) Subset.rfl
      have hQU : 0 < indepPoly G (S \ C) z := hA.2 _ hsub
      have hle1 : ∑ c ∈ S ∩ C, z c * riskRatio G z c (S \ C) ≤
          ∑ c ∈ S ∩ C, z c * riskRatio G z c (Finset.univ \ C) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcC : c ∈ C := (mem_inter.1 hc).2
        have hcNotA : c ∉ Finset.univ \ C := by simp [hcC]
        exact mul_le_mul_of_nonneg_left
          (riskRatio_mono hA hsub Subset.rfl hcNotA) (hCz c hcC)
      have hle2 : ∑ c ∈ S ∩ C, z c * riskRatio G z c (Finset.univ \ C) ≤
          ∑ c ∈ C, z c * riskRatio G z c (Finset.univ \ C) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right fun c hc _ => ?_
        exact mul_nonneg (hCz c hc) (riskRatio_pos hA Subset.rfl c).le
      have hlt : ∑ c ∈ S ∩ C, z c * riskRatio G z c (S \ C) < 1 :=
        lt_of_le_of_lt (hle1.trans hle2) hsum
      exact mul_pos hQU (by linarith)

/-- Decreasing a single coordinate (keeping it nonnegative) preserves `ℛ(G)` (singleton clique). -/
lemma inRiskRegion_update_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} (hz : InRiskRegion G z) (v : V) {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ z v) :
    InRiskRegion G (Function.update z v t) := by
  let z' := Function.update z v t
  have hC : G.IsClique (({v} : Finset V) : Set V) := by
    rw [coe_singleton]
    exact Set.pairwise_singleton _ _
  have hcongr : ∀ u ∈ Finset.univ \ ({v} : Finset V), z' u = z u := by
    intro u hu
    have huv : u ≠ v := by simpa using hu
    exact Function.update_of_ne huv t z
  have hA : InRiskRegionOn G (Finset.univ \ ({v} : Finset V)) z :=
    inRiskRegionOn_of_inRiskRegion hz _
  have hA' : InRiskRegionOn G (Finset.univ \ ({v} : Finset V)) z' := by
    refine ⟨fun u hu => ?_, fun U hU => ?_⟩
    · rw [hcongr u hu]; exact hA.1 u hu
    · rw [indepPoly_congr (fun u hu => hcongr u (hU hu))]; exact hA.2 U hU
  have hCz : ∀ c ∈ ({v} : Finset V), 0 ≤ z c := fun c _ => hz.1 c
  have hCz' : ∀ c ∈ ({v} : Finset V), 0 ≤ z' c := by
    intro c hc
    rw [mem_singleton.1 hc]
    simpa [z'] using ht0
  have hlt : ∑ c ∈ ({v} : Finset V), z c * riskRatio G z c (Finset.univ \ {v}) < 1 :=
    (inRiskRegion_clique_iff hC hA hCz).1 hz
  rw [sum_singleton] at hlt
  have hR_eq : riskRatio G z' v (Finset.univ \ {v}) = riskRatio G z v (Finset.univ \ {v}) := by
    unfold riskRatio
    rw [indepPoly_congr (fun u hu => hcongr u (sdiff_subset hu)),
      indepPoly_congr (fun u hu => hcongr u hu)]
  have hlt' : ∑ c ∈ ({v} : Finset V), z' c * riskRatio G z' c (Finset.univ \ {v}) < 1 := by
    rw [sum_singleton, hR_eq]
    have hzv' : z' v = t := Function.update_self v t z
    rw [hzv']
    have hRpos : 0 ≤ riskRatio G z v (Finset.univ \ {v}) := (riskRatio_pos hA Subset.rfl v).le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right htle hRpos) hlt
  exact (inRiskRegion_clique_iff hC hA' hCz').2 hlt'

/-- Coordinatewise downward monotonicity of `ℛ(G)`. -/
theorem inRiskRegion_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {z z' : V → ℝ} (hz : InRiskRegion G z) (hz'0 : ∀ v, 0 ≤ z' v) (hle : ∀ v, z' v ≤ z v) :
    InRiskRegion G z' := by
  have haux : ∀ S : Finset V, InRiskRegion G (fun v => if v ∈ S then z' v else z v) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using hz
    | @insert w S hw ih =>
      have hEq : (fun v => if v ∈ insert w S then z' v else z v) =
          Function.update (fun v => if v ∈ S then z' v else z v) w (z' w) := by
        ext v
        by_cases hvw : v = w
        · subst hvw; simp
        · simp [hvw]
      rw [hEq]
      refine inRiskRegion_update_le ih w (hz'0 w) ?_
      simp [hw, hle w]
  simpa using haux Finset.univ

/-- Virtual reply setting `u ↦ 0` and doubling `v ↦ 2 * z v`. -/
def virtualKillLeft (z : V → ℝ) (u v : V) (w : V) : ℝ :=
  if w = u then 0 else if w = v then 2 * z v else z w

/-- Virtual reply setting `v ↦ 0` and doubling `u ↦ 2 * z u`. -/
def virtualKillRight (z : V → ℝ) (u v : V) (w : V) : ℝ :=
  if w = v then 0 else if w = u then 2 * z u else z w

/-- Two-endpoint averaging on an edge `uv` (a 2-clique): at least one of the two virtual
replies `(0, 2 z_v)` or `(2 z_u, 0)` remains in `ℛ(G)`. -/
theorem inRiskRegion_edge_virtual_reply {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} (hz : InRiskRegion G z) {u v : V} (hadj : G.Adj u v) :
    InRiskRegion G (virtualKillLeft z u v) ∨ InRiskRegion G (virtualKillRight z u v) := by
  have huv : u ≠ v := hadj.ne
  let C : Finset V := {u, v}
  have hC : G.IsClique (C : Set V) := by
    intro a ha b hb hab
    simp only [C, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  have hA : InRiskRegionOn G (Finset.univ \ C) z := inRiskRegionOn_of_inRiskRegion hz _
  have hCz : ∀ c ∈ C, 0 ≤ z c := fun c _ => hz.1 c
  have hsum : ∑ c ∈ C, z c * riskRatio G z c (Finset.univ \ C) < 1 :=
    (inRiskRegion_clique_iff hC hA hCz).1 hz
  rw [sum_pair huv] at hsum
  have hcongrL : ∀ w ∈ Finset.univ \ C, virtualKillLeft z u v w = z w := by
    intro w hw
    have hwC : w ∉ C := (mem_sdiff.1 hw).2
    have hwu : w ≠ u := fun h => hwC (by simp [C, h])
    have hwv : w ≠ v := fun h => hwC (by simp [C, h])
    simp [virtualKillLeft, hwu, hwv]
  have hcongrR : ∀ w ∈ Finset.univ \ C, virtualKillRight z u v w = z w := by
    intro w hw
    have hwC : w ∉ C := (mem_sdiff.1 hw).2
    have hwu : w ≠ u := fun h => hwC (by simp [C, h])
    have hwv : w ≠ v := fun h => hwC (by simp [C, h])
    simp [virtualKillRight, hwu, hwv]
  have hAL : InRiskRegionOn G (Finset.univ \ C) (virtualKillLeft z u v) := by
    refine ⟨fun w hw => ?_, fun U hU => ?_⟩
    · rw [hcongrL w hw]; exact hA.1 w hw
    · rw [indepPoly_congr (fun w hw => hcongrL w (hU hw))]; exact hA.2 U hU
  have hAR : InRiskRegionOn G (Finset.univ \ C) (virtualKillRight z u v) := by
    refine ⟨fun w hw => ?_, fun U hU => ?_⟩
    · rw [hcongrR w hw]; exact hA.1 w hw
    · rw [indepPoly_congr (fun w hw => hcongrR w (hU hw))]; exact hA.2 U hU
  have hRL : ∀ c, riskRatio G (virtualKillLeft z u v) c (Finset.univ \ C) =
      riskRatio G z c (Finset.univ \ C) := by
    intro c
    unfold riskRatio
    rw [indepPoly_congr (fun w hw => hcongrL w (sdiff_subset hw)),
      indepPoly_congr (fun w hw => hcongrL w hw)]
  have hRR : ∀ c, riskRatio G (virtualKillRight z u v) c (Finset.univ \ C) =
      riskRatio G z c (Finset.univ \ C) := by
    intro c
    unfold riskRatio
    rw [indepPoly_congr (fun w hw => hcongrR w (sdiff_subset hw)),
      indepPoly_congr (fun w hw => hcongrR w hw)]
  have hCL : ∀ c ∈ C, 0 ≤ virtualKillLeft z u v c := by
    intro c hc
    simp only [C, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp [virtualKillLeft]
    · simp [virtualKillLeft, huv.symm]; linarith [hz.1 c]
  have hCR : ∀ c ∈ C, 0 ≤ virtualKillRight z u v c := by
    intro c hc
    simp only [C, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp [virtualKillRight, huv]; linarith [hz.1 c]
    · simp [virtualKillRight]
  by_cases hleft : 2 * z v * riskRatio G z v (Finset.univ \ C) < 1
  · left
    refine (inRiskRegion_clique_iff hC hAL hCL).2 ?_
    rw [sum_pair huv, hRL u, hRL v]
    simp [virtualKillLeft, huv.symm]
    linarith
  · right
    refine (inRiskRegion_clique_iff hC hAR hCR).2 ?_
    rw [sum_pair huv, hRR u, hRR v]
    simp [virtualKillRight, huv]
    linarith

end Conjectures.CiobaSavvasShutout
-- from Conjectures.CiobaSavvasShutoutStrategy.lean

/-!
# Cioba–Savvas Shutout Number Conjecture — Breaker's Risk-Region Strategy

Defines live vertices and the dynamic risk vector `z_v = 2^{r_v - (s - 1)}`, proves the
one-step safety margin `r_v ≤ s - 2` (`r_v + 2 ≤ s`), rules out immediate Maker wins
(including on odd-size boards), establishes existence of an unclaimed incident edge at any
live endpoint, implements Breaker's reply in all cases (0, 1, or 2 live endpoints), and
deduces `BreakerWinsImmediate G s` from initial membership in `ℛ(G)`.
-/

open Finset

namespace Conjectures.CiobaSavvasShutout

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex is live if its host degree is at least `s` and Breaker has claimed no edge there. -/
def IsLive (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (B : Finset (Sym2 V)) (v : V) : Prop :=
  s ≤ G.degree v ∧ breakerDeg B v = 0

instance instDecidableIsLive (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) (B : Finset (Sym2 V)) (v : V) : Decidable (IsLive G s B v) :=
  inferInstanceAs (Decidable (s ≤ G.degree v ∧ breakerDeg B v = 0))

/-- Dynamic risk vector: `z_v = 2^{r_v - (s - 1)}` if `v` is live, and `0` otherwise. -/
noncomputable def riskVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) (M B : Finset (Sym2 V)) (v : V) : ℝ :=
  if IsLive G s B v then (2 : ℝ) ^ ((makerDeg M v : ℤ) - ((s : ℤ) - 1)) else 0

lemma riskVec_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) (M B : Finset (Sym2 V)) (v : V) :
    0 ≤ riskVec G s M B v := by
  unfold riskVec
  split_ifs
  · exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  · exact le_rfl

/-- Safety-margin invariant: whenever `riskVec ∈ ℛ(G)`, every live vertex has `r_v + 2 ≤ s`
(in particular `r_v ≤ s - 2`). -/
theorem makerDeg_add_two_le_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)}
    (hr : InRiskRegion G (riskVec G s M B)) {v : V} (hv : IsLive G s B v) :
    makerDeg M v + 2 ≤ s := by
  have hlt : riskVec G s M B v < 1 := coord_lt_one_of_inRiskRegion hr v
  simp only [riskVec, hv, ↓reduceIte] at hlt
  have hexp : (makerDeg M v : ℤ) - ((s : ℤ) - 1) < 0 := by
    refine lt_of_not_ge fun hge => ?_
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((makerDeg M v : ℤ) - ((s : ℤ) - 1)) :=
      one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    exact not_le_of_gt hlt h1
  omega

lemma not_hasShutout_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B)) :
    ¬ HasShutout (V := V) s M B := by
  rintro ⟨v, hms, hbv⟩
  have hpart := incident_degree_partition hvalid v
  have hlive : IsLive G s B v := ⟨by omega, hbv⟩
  have hmargin := makerDeg_add_two_le_of_inRiskRegion hr hlive
  omega

/-- Maker's move cannot win immediately (covering also termination on an odd-sized board). -/
theorem not_hasShutout_after_maker_move {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)} {e : Sym2 V}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B))
    (he : e ∈ freeEdges G M B) :
    ¬ HasShutout (V := V) s (insert e M) B := by
  rintro ⟨v, hms, hbv⟩
  have hvalid' := (validBoard_insert_maker hvalid he).1
  have hpart := incident_degree_partition hvalid' v
  have hlive : IsLive G s B v := ⟨by omega, hbv⟩
  have hmargin := makerDeg_add_two_le_of_inRiskRegion hr hlive
  have heM : e ∉ M := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at he
    exact he.2.1
  have hdeg := makerDeg_insert heM v
  split_ifs at hdeg <;> omega

/-- After Maker claims `e`, every live endpoint of `e` still has an unclaimed incident edge. -/
theorem exists_free_edge_incident_of_live {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)} {e : Sym2 V}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B))
    (he : e ∈ freeEdges G M B) {a : V} (ha : a ∈ e) (hlive : IsLive G s B a) :
    ∃ f ∈ freeEdges G (insert e M) B, a ∈ f := by
  have hvalid' := (validBoard_insert_maker hvalid he).1
  have hpart := incident_degree_partition hvalid' a
  have hmargin := makerDeg_add_two_le_of_inRiskRegion hr hlive
  have heM : e ∉ M := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at he
    exact he.2.1
  have hdeg := makerDeg_insert heM a
  simp only [ha, ↓reduceIte] at hdeg
  have hdegG : s ≤ G.degree a := hlive.1
  have hb0 : breakerDeg B a = 0 := hlive.2
  have hpos : 0 < #{f ∈ freeEdges G (insert e M) B | a ∈ f} := by omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter] at hf
  exact ⟨f, hf.1, hf.2⟩

lemma not_isLive_insert_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {B : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∉ B) {a : V} (ha : a ∈ f) :
    ¬ IsLive G s (insert f B) a := by
  intro h
  have h0 := h.2
  rw [breakerDeg_insert hf a] at h0
  simp only [ha, ↓reduceIte] at h0
  omega

lemma not_isLive_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {B : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∉ B) {w : V}
    (hn : ¬ IsLive G s B w) :
    ¬ IsLive G s (insert f B) w := by
  intro h
  apply hn
  refine ⟨h.1, ?_⟩
  have h0 := h.2
  rw [breakerDeg_insert hf w] at h0
  by_cases hw : w ∈ f
  · simp only [hw, ↓reduceIte] at h0
    omega
  · simp only [hw, ↓reduceIte, add_zero] at h0
    exact h0

/-- Case 0: if neither endpoint of Maker's edge `s(u, v)` is live, any free reply preserves `ℛ(G)`. -/
lemma reply_neither_live {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)} {u v : V}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B))
    (he : s(u, v) ∈ freeEdges G M B)
    (hu : ¬ IsLive G s B u) (hv : ¬ IsLive G s B v)
    {f : Sym2 V} (hf : f ∈ freeEdges G (insert s(u, v) M) B) :
    InRiskRegion G (riskVec G s (insert s(u, v) M) (insert f B)) := by
  have _ := hvalid
  have heM : s(u, v) ∉ M := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at he
    exact he.2.1
  have hfB : f ∉ B := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at hf
    exact hf.2.2
  refine inRiskRegion_mono hr (riskVec_nonneg G s (insert s(u, v) M) (insert f B)) (fun w => ?_)
  by_cases hw : IsLive G s (insert f B) w
  · have hwB : IsLive G s B w := by
      by_contra hnw
      exact not_isLive_mono hfB hnw hw
    have hwu : w ≠ u := fun h => hu (h ▸ hwB)
    have hwv : w ≠ v := fun h => hv (h ▸ hwB)
    have hwmem : w ∉ s(u, v) := by
      rw [Sym2.mem_iff]
      tauto
    simp only [riskVec, hw, hwB, makerDeg_insert heM w, hwmem, ↓reduceIte, add_zero]
    exact le_rfl
  · simp only [riskVec, hw, ↓reduceIte]
    exact riskVec_nonneg G s M B w

/-- Unified implementation of a virtual reply killing live endpoint `u` (covering both the
one-live-endpoint case and either branch of the two-live-endpoint case, including any extra
risk decrease if Breaker's actual edge `f` hits another live vertex). -/
lemma reply_kill_live_endpoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)} {u v : V}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B))
    (he : s(u, v) ∈ freeEdges G M B) (hu : IsLive G s B u)
    (hvirt : InRiskRegion G (virtualKillLeft (riskVec G s M B) u v)) :
    ∃ f ∈ freeEdges G (insert s(u, v) M) B,
      InRiskRegion G (riskVec G s (insert s(u, v) M) (insert f B)) := by
  obtain ⟨f, hf, huf⟩ := exists_free_edge_incident_of_live hvalid hr he (by simp : u ∈ s(u, v)) hu
  have heM : s(u, v) ∉ M := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at he
    exact he.2.1
  have hfB : f ∉ B := by
    simp only [freeEdges, mem_sdiff, mem_union, not_or] at hf
    exact hf.2.2
  refine ⟨f, hf, inRiskRegion_mono hvirt
    (riskVec_nonneg G s (insert s(u, v) M) (insert f B)) (fun w => ?_)⟩
  by_cases hwu : w = u
  · subst hwu
    have hnu : ¬ IsLive G s (insert f B) w := not_isLive_insert_of_mem hfB huf
    simp [riskVec, virtualKillLeft, hnu]
  · by_cases hwv : w = v
    · subst hwv
      simp only [virtualKillLeft, hwu, ↓reduceIte]
      by_cases hw : IsLive G s (insert f B) w
      · have hwB : IsLive G s B w := by
          by_contra hnw
          exact not_isLive_mono hfB hnw hw
        have hmem : w ∈ s(u, w) := by simp
        simp only [riskVec, hw, hwB, makerDeg_insert heM w, hmem, ↓reduceIte]
        have hexp : ((makerDeg M w + 1 : ℕ) : ℤ) - ((s : ℤ) - 1) =
            ((makerDeg M w : ℤ) - ((s : ℤ) - 1)) + 1 := by omega
        rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      · simp only [riskVec, hw, ↓reduceIte]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (riskVec_nonneg G s M B w)
    · simp only [virtualKillLeft, hwu, hwv, ↓reduceIte]
      by_cases hw : IsLive G s (insert f B) w
      · have hwB : IsLive G s B w := by
          by_contra hnw
          exact not_isLive_mono hfB hnw hw
        have hwmem : w ∉ s(u, v) := by
          rw [Sym2.mem_iff]
          tauto
        simp only [riskVec, hw, hwB, makerDeg_insert heM w, hwmem, ↓reduceIte, add_zero]
        exact le_rfl
      · simp only [riskVec, hw, ↓reduceIte]
        exact riskVec_nonneg G s M B w

/-- Full Breaker response step across all cases (0, 1, or 2 live endpoints). -/
theorem exists_breaker_reply_preserving_risk {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {M B : Finset (Sym2 V)} {e : Sym2 V}
    (hvalid : ValidBoard G M B) (hr : InRiskRegion G (riskVec G s M B))
    (he : e ∈ freeEdges G M B) (hne : (freeEdges G (insert e M) B).Nonempty) :
    ∃ f ∈ freeEdges G (insert e M) B,
      InRiskRegion G (riskVec G s (insert e M) (insert f B)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by
      have hmem : s(u, v) ∈ G.edgeFinset := (mem_sdiff.mp he).1
      exact SimpleGraph.mem_edgeFinset.mp hmem
    by_cases hu : IsLive G s B u
    · by_cases hv : IsLive G s B v
      · rcases inRiskRegion_edge_virtual_reply hr hadj with hL | hR
        · exact reply_kill_live_endpoint hvalid hr he hu hL
        · have he' : s(v, u) ∈ freeEdges G M B := by rwa [Sym2.eq_swap]
          have hR' : InRiskRegion G (virtualKillLeft (riskVec G s M B) v u) := hR
          simpa [Sym2.eq_swap] using reply_kill_live_endpoint hvalid hr he' hv hR'
      · have hvirt : InRiskRegion G (virtualKillLeft (riskVec G s M B) u v) := by
          refine inRiskRegion_mono hr (fun w => ?_) (fun w => ?_)
          · unfold virtualKillLeft
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (riskVec_nonneg G s M B v)
            · exact riskVec_nonneg G s M B w
          · unfold virtualKillLeft
            split_ifs with h1 h2
            · exact riskVec_nonneg G s M B w
            · subst h2
              simp [riskVec, hv]
            · exact le_rfl
        exact reply_kill_live_endpoint hvalid hr he hu hvirt
    · by_cases hv : IsLive G s B v
      · have he' : s(v, u) ∈ freeEdges G M B := by rwa [Sym2.eq_swap]
        have hvirt : InRiskRegion G (virtualKillLeft (riskVec G s M B) v u) := by
          refine inRiskRegion_mono hr (fun w => ?_) (fun w => ?_)
          · unfold virtualKillLeft
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (riskVec_nonneg G s M B u)
            · exact riskVec_nonneg G s M B w
          · unfold virtualKillLeft
            split_ifs with h1 h2
            · exact riskVec_nonneg G s M B w
            · subst h2
              simp [riskVec, hu]
            · exact le_rfl
        simpa [Sym2.eq_swap] using reply_kill_live_endpoint hvalid hr he' hv hvirt
      · obtain ⟨f, hf⟩ := hne
        exact ⟨f, hf, reply_neither_live hvalid hr he hu hv hf⟩

/-- Inductive game-tree win: if the invariant holds at a valid Maker-to-move position with
`k = #(freeEdges G M B)`, Breaker wins the immediate `s`-shutout game from that position. -/
theorem breakerWinsImmAux_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} :
    ∀ (k : ℕ) (M B : Finset (Sym2 V)),
      ValidBoard G M B →
      #(freeEdges G M B) = k →
      InRiskRegion G (riskVec G s M B) →
      BreakerWinsImmAux G s k true M B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M B hvalid hcard hr
    match k with
    | 0 =>
      exact not_hasShutout_of_inRiskRegion hvalid hr
    | 1 =>
      refine ⟨not_hasShutout_of_inRiskRegion hvalid hr, fun e he => ?_⟩
      exact not_hasShutout_after_maker_move hvalid hr he
    | m + 2 =>
      refine ⟨not_hasShutout_of_inRiskRegion hvalid hr, fun e he => ?_⟩
      have hno1 : ¬ HasShutout (V := V) s (insert e M) B :=
        not_hasShutout_after_maker_move hvalid hr he
      obtain ⟨hvalid1, hcard1⟩ := validBoard_insert_maker hvalid he
      have hcard1' : #(freeEdges G (insert e M) B) = m + 1 := by omega
      have hne : (freeEdges G (insert e M) B).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨f, hf, hr2⟩ := exists_breaker_reply_preserving_risk hvalid hr he hne
      obtain ⟨hvalid2, hcard2⟩ := validBoard_insert_breaker hvalid1 hf
      have hcard2' : #(freeEdges G (insert e M) (insert f B)) = m := by omega
      exact ⟨hno1, f, hf, ih m (by omega) (insert e M) (insert f B) hvalid2 hcard2' hr2⟩

/-- If the initial empty board lies in `ℛ(G)`, Breaker has a winning strategy in the
immediate `s`-shutout game on `G`. -/
theorem breakerWinsImmediate_of_inRiskRegion {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hr : InRiskRegion G (riskVec G s ∅ ∅)) :
    BreakerWinsImmediate G s := by
  exact breakerWinsImmAux_of_inRiskRegion #G.edgeFinset ∅ ∅ (validBoard_empty G)
    (by simp [freeEdges]) hr

end Conjectures.CiobaSavvasShutout
-- from Conjectures.CiobaSavvasShutout.lean

/-!
# Cioba–Savvas Shutout Number Conjecture — Main Theorem and Corollaries

Resolves Conjecture 3.2 (and hence Conjecture 3.3) of Cioba–Savvas,
*Shutout Games on Graphs*, Mathematika 61 (2015), 523–530:
- Main Theorem: if `s ≥ 2`, `D = Δ(G) ≥ 1`, and `2^{1 - s} ≤ D^D / (D + 1)^{D + 1}`,
  then Breaker has a winning strategy in the immediate `s`-shutout game (and hence in
  the free `s`-star game);
- Bernoulli bound with `x = 1 / (2 D)`: Breaker wins whenever `s ≥ 3` and `Δ(G) ≤ 2^{s - 3}`;
- Literal corollaries: `σ(s) ≥ τ(s) > 2^{s - 3}` for every `s ≥ 3`, and `σ(s) ≥ 2^s / 8`
  for every positive integer `s ≥ 1` (including `s = 1, 2`), exposed both universally over
  arbitrary finite simple graphs, unconditionally in `ℕ∞`, and bridged to `sInf` in `ℕ`.
-/

namespace Conjectures.CiobaSavvasShutout

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma riskVec_empty_le (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (v : V) :
    riskVec G s ∅ ∅ v ≤ (2 : ℝ) ^ (1 - (s : ℤ)) := by
  unfold riskVec
  split_ifs with h
  · have hexp : (makerDeg (∅ : Finset (Sym2 V)) v : ℤ) - ((s : ℤ) - 1) = 1 - (s : ℤ) := by
      simp [makerDeg]
    rw [hexp]
  · exact zpow_nonneg (by norm_num) _

lemma init_threshold_eq {D : ℕ} (hD : 1 ≤ D) :
    let x : ℝ := 1 / ((D : ℝ) + 1)
    0 < x ∧ x < 1 ∧
      x * (1 - x) ^ D = (D : ℝ) ^ D / ((D : ℝ) + 1) ^ (D + 1) := by
  intro x
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD1pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one hD1pos]
    linarith
  · have h1x : 1 - x = (D : ℝ) / ((D : ℝ) + 1) := by
      dsimp [x]
      field_simp
      ring
    rw [h1x, div_pow]
    dsimp [x]
    rw [div_mul_div_comm, one_mul, mul_comm ((D : ℝ) + 1), ← pow_succ]

/-- **Main Theorem (immediate shutout game).**
If `s ≥ 2`, `D = Δ(G) ≥ 1`, and `2^{1 - s} ≤ D^D / (D + 1)^{D + 1}`, then Breaker has a
winning strategy in the immediate `s`-shutout game on `G`. -/
theorem breaker_wins_immediate_of_degree_cond
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 2 ≤ s) (hD : 1 ≤ G.maxDegree)
    (hcond : (2 : ℝ) ^ (1 - (s : ℤ)) ≤
      (G.maxDegree : ℝ) ^ G.maxDegree / ((G.maxDegree : ℝ) + 1) ^ (G.maxDegree + 1)) :
    BreakerWinsImmediate G s := by
  have _ := hs
  obtain ⟨hx0, hx1, heq⟩ := init_threshold_eq hD
  refine breakerWinsImmediate_of_inRiskRegion ?_
  refine inRiskRegion_of_le_init (fun v => G.degree_le_maxDegree v) hx0 hx1
    (riskVec_nonneg G s ∅ ∅) ?_
  intro v
  exact (riskVec_empty_le G s v).trans (hcond.trans_eq heq.symm)

/-- **Main Theorem (free `s`-star game).**
Under the same degree hypothesis, Breaker also prevents a free `s`-star on `G`. -/
theorem breaker_wins_freeStar_of_degree_cond
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 2 ≤ s) (hD : 1 ≤ G.maxDegree)
    (hcond : (2 : ℝ) ^ (1 - (s : ℤ)) ≤
      (G.maxDegree : ℝ) ^ G.maxDegree / ((G.maxDegree : ℝ) + 1) ^ (G.maxDegree + 1)) :
    BreakerWinsFreeStar G s :=
  breakerWinsImmediate_imp_breakerWinsFreeStar G s
    (breaker_wins_immediate_of_degree_cond G hs hD hcond)

/-- Bernoulli initialization bound with `x = 1 / (2 D)`: for `D ≥ 1`,
`1 / (4 D) ≤ (1 / (2 D)) * (1 - 1 / (2 D))^D`. -/
lemma bernoulli_quarter_le_init {D : ℕ} (hD : 1 ≤ D) :
    let x : ℝ := 1 / (2 * (D : ℝ))
    0 < x ∧ x < 1 ∧ 1 / (4 * (D : ℝ)) ≤ x * (1 - x) ^ D := by
  intro x
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx1 : x < 1 := by linarith
  refine ⟨hx0, hx1, ?_⟩
  have hbern : 1 + (D : ℝ) * (-x) ≤ (1 + (-x)) ^ D :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) D
  have hhalf : 1 / 2 ≤ (1 - x) ^ D := by
    have hmul : (D : ℝ) * (-x) = -(1 / 2) := by
      dsimp [x]
      field_simp
    have h1 : 1 - x = 1 + (-x) := sub_eq_add_neg 1 x
    rw [h1]
    linarith
  have hmul : x * (1 / 2) ≤ x * (1 - x) ^ D :=
    mul_le_mul_of_nonneg_left hhalf hx0.le
  have hq : 1 / (4 * (D : ℝ)) = x * (1 / 2) := by
    dsimp [x]
    ring
  linarith

/-- Trivial degree obstruction: if `Δ(G) < s`, no vertex can ever acquire `s` Maker edges,
so Breaker wins the immediate `s`-shutout game trivially. -/
theorem breaker_wins_immediate_of_maxDegree_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (h : G.maxDegree < s) :
    BreakerWinsImmediate G s := by
  refine breakerWinsImmediate_of_inRiskRegion ?_
  refine inRiskRegion_of_le_init (fun v => G.degree_le_maxDegree v)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (riskVec_nonneg G s ∅ ∅) ?_
  intro v
  have hnot : ¬ IsLive G s ∅ v := by
    intro hlive
    have hv := G.degree_le_maxDegree v
    exact absurd hlive.1 (by omega)
  have hzero : riskVec G s ∅ ∅ v = 0 := by
    unfold riskVec
    simp [hnot]
  rw [hzero]
  positivity

/-- Exponential degree threshold: for every `s ≥ 3` and every finite simple graph `G` with
`Δ(G) ≤ 2^{s - 3}`, Breaker prevents even an immediate `s`-shutout (and hence a free `s`-star). -/
theorem breaker_wins_immediate_of_maxDegree_le
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s)
    (hD : G.maxDegree ≤ 2 ^ (s - 3)) :
    BreakerWinsImmediate G s := by
  by_cases hD0 : G.maxDegree = 0
  · exact breaker_wins_immediate_of_maxDegree_lt G (by omega)
  · have hD1 : 1 ≤ G.maxDegree := Nat.pos_of_ne_zero hD0
    obtain ⟨hx0, hx1, hbern⟩ := bernoulli_quarter_le_init hD1
    refine breakerWinsImmediate_of_inRiskRegion ?_
    refine inRiskRegion_of_le_init (fun v => G.degree_le_maxDegree v) hx0 hx1
      (riskVec_nonneg G s ∅ ∅) ?_
    intro v
    have hpow : (2 : ℝ) ^ (1 - (s : ℤ)) ≤ 1 / (4 * (G.maxDegree : ℝ)) := by
      have hD_real : (G.maxDegree : ℝ) ≤ (2 : ℝ) ^ (s - 3) := by exact_mod_cast hD
      have h4D : 4 * (G.maxDegree : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
        have hsplit : s - 1 = (s - 3) + 2 := by omega
        rw [hsplit, pow_add]
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]
        linarith
      have hpos1 : (0 : ℝ) < 4 * (G.maxDegree : ℝ) := by
        have : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr hD1
        positivity
      have hrecip : 1 / (2 : ℝ) ^ (s - 1) ≤ 1 / (4 * (G.maxDegree : ℝ)) :=
        one_div_le_one_div_of_le hpos1 h4D
      have hzpow : (2 : ℝ) ^ (1 - (s : ℤ)) = 1 / (2 : ℝ) ^ (s - 1) := by
        have hexp : (1 - (s : ℤ)) = -((s - 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_neg, zpow_natCast, one_div]
      linarith
    exact (riskVec_empty_le G s v).trans (hpow.trans hbern)

/-- Contrapositive universal bound for `s ≥ 3`: any finite simple graph on which Maker forces
an immediate `s`-shutout has `Δ(G) > 2^{s - 3}`. -/
theorem maxDegree_gt_of_makerWinsImmediate
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s)
    (hm : MakerWinsImmediate G s) :
    2 ^ (s - 3) < G.maxDegree := by
  by_contra! hle
  have hb : BreakerWinsImmediate G s := breaker_wins_immediate_of_maxDegree_le G hs hle
  rw [breakerWinsImmediate_iff_not_makerWinsImmediate] at hb
  exact hb hm

/-- Universal lower bound for all `s ≥ 1` (including `s = 1, 2`): any finite simple graph on
which Maker forces a free `s`-star has `Δ(G) ≥ 2^s / 8`. -/
theorem maxDegree_ge_of_makerWinsFreeStar
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s)
    (hm : MakerWinsFreeStar G s) :
    (2 : ℝ) ^ s / 8 ≤ (G.maxDegree : ℝ) := by
  by_cases hs3 : 3 ≤ s
  · have himm : MakerWinsImmediate G s := makerWinsFreeStar_imp_makerWinsImmediate G s hm
    have hgt : 2 ^ (s - 3) < G.maxDegree := maxDegree_gt_of_makerWinsImmediate G hs3 himm
    have hle : (2 : ℝ) ^ (s - 3) ≤ (G.maxDegree : ℝ) := by
      exact_mod_cast hgt.le
    have hpow : (2 : ℝ) ^ s / 8 = (2 : ℝ) ^ (s - 3) := by
      have hsplit : s = (s - 3) + 3 := by omega
      conv_lhs => rw [hsplit, pow_add]
      norm_num
    linarith
  · have hs_le : s ≤ G.maxDegree := by
      by_contra! hlt
      have hb : BreakerWinsImmediate G s := breaker_wins_immediate_of_maxDegree_lt G hlt
      have hbf : BreakerWinsFreeStar G s := breakerWinsImmediate_imp_breakerWinsFreeStar G s hb
      rw [breakerWinsFreeStar_iff_not_makerWinsFreeStar] at hbf
      exact hbf hm
    have hs12 : s = 1 ∨ s = 2 := by omega
    rcases hs12 with rfl | rfl
    · norm_num
      linarith [show (1 : ℝ) ≤ (G.maxDegree : ℝ) by exact_mod_cast hs_le]
    · norm_num
      linarith [show (2 : ℝ) ≤ (G.maxDegree : ℝ) by exact_mod_cast hs_le]

end MainTheorem

section ShutoutNumberCorollaries

/-- Unconditional `ℕ∞` shutout-number bound for `s ≥ 3`: `σ(s) ≥ τ(s) > 2^{s - 3}`. -/
theorem shutout_numbers_ge_three {s : ℕ} (hs : 3 ≤ s) :
    ((2 ^ (s - 3) : ℕ) : ℕ∞) < tau s ∧ tau s ≤ sigma s := by
  refine ⟨?_, tau_le_sigma s⟩
  have hle : ((2 ^ (s - 3) + 1 : ℕ) : ℕ∞) ≤ tau s := by
    refine le_sInf ?_
    rintro x ⟨d, ⟨n, G, _, rfl, hm⟩, rfl⟩
    have hgt : 2 ^ (s - 3) < G.maxDegree := maxDegree_gt_of_makerWinsImmediate G hs hm
    exact_mod_cast Nat.succ_le_of_lt hgt
  have hlt : ((2 ^ (s - 3) : ℕ) : ℕ∞) < ((2 ^ (s - 3) + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self (2 ^ (s - 3))
  exact lt_of_lt_of_le hlt hle

/-- Unconditional `ℕ∞` lower bound for every positive integer `s ≥ 1`: `8 * σ(s) ≥ 2^s`. -/
theorem sigma_ge_two_pow_div_eight {s : ℕ} (hs : 1 ≤ s) :
    ((2 ^ s : ℕ) : ℕ∞) ≤ 8 * sigma s := by
  let k : ℕ := (2 ^ s + 7) / 8
  have hk_le : (k : ℕ∞) ≤ sigma s := by
    refine le_sInf ?_
    rintro x ⟨d, ⟨n, G, _, rfl, hm⟩, rfl⟩
    have hge : (2 : ℝ) ^ s / 8 ≤ (G.maxDegree : ℝ) :=
      maxDegree_ge_of_makerWinsFreeStar G hs hm
    have hnat : 2 ^ s ≤ 8 * G.maxDegree := by
      have hreal : (2 : ℝ) ^ s ≤ 8 * (G.maxDegree : ℝ) := by linarith
      exact_mod_cast hreal
    exact_mod_cast (show k ≤ G.maxDegree by dsimp [k]; omega)
  have hmul : (8 : ℕ∞) * (k : ℕ∞) ≤ 8 * sigma s :=
    mul_le_mul_of_nonneg_left hk_le (by simp)
  have hpow : ((2 ^ s : ℕ) : ℕ∞) ≤ ((8 * k : ℕ) : ℕ∞) := by
    exact_mod_cast (show 2 ^ s ≤ 8 * k by dsimp [k]; omega)
  have hcast : ((8 * k : ℕ) : ℕ∞) = (8 : ℕ∞) * (k : ℕ∞) := by push_cast; rfl
  exact hpow.trans (hcast ▸ hmul)

/-- `ℕ`-valued `sInf` bridge for `s ≥ 3`: whenever `FreeStarWinningDegrees s` is nonempty,
`σ_ℕ(s) ≥ τ_ℕ(s) > 2^{s - 3}`. -/
theorem shutout_numbers_nat_ge_three {s : ℕ} (hs : 3 ≤ s)
    (hne : (FreeStarWinningDegrees s).Nonempty) :
    2 ^ (s - 3) < tauNat s ∧ tauNat s ≤ sigmaNat s := by
  refine ⟨?_, tauNat_le_sigmaNat hne⟩
  have himm_ne : (ImmediateWinningDegrees s).Nonempty :=
    hne.mono (freeStarWinningDegrees_subset_immediateWinningDegrees s)
  obtain ⟨n, G, _, hdeg, hm⟩ := Nat.sInf_mem himm_ne
  unfold tauNat
  rw [← hdeg]
  exact maxDegree_gt_of_makerWinsImmediate G hs hm

/-- `ℕ`-valued `sInf` bridge for all `s ≥ 1`: whenever `FreeStarWinningDegrees s` is nonempty,
`σ_ℕ(s) ≥ 2^s / 8` in `ℝ`. -/
theorem sigmaNat_ge_two_pow_div_eight {s : ℕ} (hs : 1 ≤ s)
    (hne : (FreeStarWinningDegrees s).Nonempty) :
    (2 : ℝ) ^ s / 8 ≤ (sigmaNat s : ℝ) := by
  obtain ⟨n, G, _, hdeg, hm⟩ := Nat.sInf_mem hne
  unfold sigmaNat
  rw [← hdeg]
  exact maxDegree_ge_of_makerWinsFreeStar G hs hm

end ShutoutNumberCorollaries

end Conjectures.CiobaSavvasShutout

namespace ShutoutBridge

open Conjectures.CiobaSavvasShutout

variable {n : ℕ}

theorem incidents_eq (S : Finset (Sym2 (Fin n))) (v : Fin n) :
    Prove2MeShutoutBreakerStrategy.incidents S v = makerDeg S v := by
  classical
  unfold Prove2MeShutoutBreakerStrategy.incidents makerDeg
  congr 1

theorem freeStar_iff (s : ℕ) (M B : Finset (Sym2 (Fin n))) :
    Prove2MeShutoutBreakerStrategy.FreeStar s M B ↔ HasShutout s M B := by
  unfold Prove2MeShutoutBreakerStrategy.FreeStar HasShutout
  have hb : ∀ v, Prove2MeShutoutBreakerStrategy.incidents B v = breakerDeg B v := by
    intro v; rw [incidents_eq]; rfl
  simp only [incidents_eq]
  rfl

theorem sdiff_insert_left (E M B : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    E \ (insert e M ∪ B) = (E \ (M ∪ B)).erase e := by
  ext f; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto

theorem sdiff_insert_right (E M B : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    E \ (M ∪ insert e B) = (E \ (M ∪ B)).erase e := by
  ext f; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto

theorem safe_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ) :
    ∀ t (mk : Bool) (M B : Finset (Sym2 (Fin n))), (G.edgeFinset \ (M ∪ B)).card = t →
      (Prove2MeShutoutBreakerStrategy.safe G.edgeFinset s t mk M B ↔
        BreakerWinsImmAux G s t mk M B) := by
  intro t
  induction t with
  | zero =>
    intro mk M B _
    simp only [Prove2MeShutoutBreakerStrategy.safe, BreakerWinsImmAux, freeStar_iff]
  | succ t ih =>
    intro mk M B hc
    have hne : G.edgeFinset \ (M ∪ B) ≠ ∅ := by
      intro h; rw [h] at hc; simp at hc
    cases mk
    · simp only [Prove2MeShutoutBreakerStrategy.safe, BreakerWinsImmAux, freeStar_iff,
        Bool.false_eq_true, if_false, hne, false_or, freeEdges]
      apply and_congr Iff.rfl
      constructor
      · rintro ⟨e, he, h⟩
        refine ⟨e, he, (ih true M (insert e B) ?_).1 h⟩
        rw [sdiff_insert_right, Finset.card_erase_of_mem he, hc]; rfl
      · rintro ⟨e, he, h⟩
        refine ⟨e, he, (ih true M (insert e B) ?_).2 h⟩
        rw [sdiff_insert_right, Finset.card_erase_of_mem he, hc]; rfl
    · simp only [Prove2MeShutoutBreakerStrategy.safe, BreakerWinsImmAux, freeStar_iff,
        if_true, hne, false_or, freeEdges]
      apply and_congr Iff.rfl
      constructor
      · intro h e he
        exact (ih false (insert e M) B (by
          rw [sdiff_insert_left, Finset.card_erase_of_mem he, hc]; rfl)).1 (h e he)
      · intro h e he
        exact (ih false (insert e M) B (by
          rw [sdiff_insert_left, Finset.card_erase_of_mem he, hc]; rfl)).2 (h e he)

theorem edges_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Prove2MeShutoutBreakerStrategy.edges G = G.edgeFinset := by
  ext e; simp [Prove2MeShutoutBreakerStrategy.edges]

theorem breakerWins_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ) :
    Prove2MeShutoutBreakerStrategy.BreakerWins G s ↔ BreakerWinsImmediate G s := by
  unfold Prove2MeShutoutBreakerStrategy.BreakerWins BreakerWinsImmediate
  rw [edges_eq]
  exact safe_iff G s _ true ∅ ∅ (by simp)

theorem maxDegree_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Prove2MeShutoutBreakerStrategy.maxDegree G = G.maxDegree := by
  classical
  unfold Prove2MeShutoutBreakerStrategy.maxDegree
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    convert G.degree_le_maxDegree v <;> rfl
  · apply G.maxDegree_le_of_forall_degree_le
    intro v
    convert Finset.le_sup (f := fun v : Fin n => G.degree v) (Finset.mem_univ v) <;> rfl

end ShutoutBridge

theorem solution (n s : ℕ) (hs : 0 < s) (G : SimpleGraph (Fin n)) :
    (Prove2MeShutoutBreakerStrategy.maxDegree G : ℝ) < (2:ℝ)^s/8 →
      Prove2MeShutoutBreakerStrategy.BreakerWins G s := by
  classical
  intro h
  rw [ShutoutBridge.breakerWins_iff]
  rw [ShutoutBridge.maxDegree_eq] at h
  by_cases h3 : 3 ≤ s
  · apply Conjectures.CiobaSavvasShutout.breaker_wins_immediate_of_maxDegree_le G h3
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    rw [show k + 3 - 3 = k by omega]
    have e : (2:ℝ)^(k+3)/8 = ((2^k : ℕ) : ℝ) := by rw [pow_add]; push_cast; ring
    rw [e] at h
    exact_mod_cast le_of_lt h
  · apply Conjectures.CiobaSavvasShutout.breaker_wins_immediate_of_maxDegree_lt G
    have hle : (2:ℝ)^s ≤ 4 := by
      calc (2:ℝ)^s ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have h1 : (G.maxDegree : ℝ) < 1 := by linarith
    have h0 : G.maxDegree < 1 := by exact_mod_cast h1
    omega
