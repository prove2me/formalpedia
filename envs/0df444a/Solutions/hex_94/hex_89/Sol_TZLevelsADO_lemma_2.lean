-- Prove2me | solution 1 for TZLevelsADO.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:06:17.398231+00:00
-- url     : https://prove2.me/submissions/727bad47-d023-4fd4-87a1-ed2398457ab7

import Mathlib
import Definitions.hex_8c.hex_70.Def_TZLevelsADO_Hierarchy

namespace TZLevelsADO

namespace TZLib

/-- Reverse a walk: reverse the list and flip each orientation. -/
def rev (G : Graph) (W : List (Fin G.m × Bool)) : List (Fin G.m × Bool) :=
  (W.map fun s => (s.1, !s.2)).reverse

theorem isWalk_append (G : Graph) :
    ∀ (W₁ W₂ : List (Fin G.m × Bool)) (u x v : Fin G.n),
      IsWalk G u x W₁ → IsWalk G x v W₂ → IsWalk G u v (W₁ ++ W₂)
  | [], W₂, u, x, v, h₁, h₂ => by
    simp only [IsWalk] at h₁
    subst h₁
    simpa using h₂
  | s :: W₁, W₂, u, x, v, h₁, h₂ => by
    obtain ⟨h1, h1'⟩ := h₁
    exact ⟨h1, isWalk_append G W₁ W₂ _ x v h1' h₂⟩

theorem isWalk_rev (G : Graph) :
    ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n), IsWalk G u v W → IsWalk G v u (rev G W)
  | [], u, v, h => by
    simp only [IsWalk] at h
    subst h
    simp [rev, IsWalk]
  | s :: W, u, v, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := isWalk_rev G W _ v h2
    have : rev G (s :: W) = rev G W ++ [(s.1, !s.2)] := by
      simp [rev]
    rw [this]
    refine isWalk_append G _ _ v (G.head s) u ih ?_
    refine ⟨?_, ?_⟩
    · cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]
    · show G.head (s.1, !s.2) = u
      rw [← h1]
      cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]

theorem walkLen_rev (G : Graph) (W : List (Fin G.m × Bool)) :
    walkLen G (rev G W) = walkLen G W := by
  simp [walkLen, rev, List.map_reverse, List.sum_reverse, Function.comp_def]

theorem walkLen_append (G : Graph) (W₁ W₂ : List (Fin G.m × Bool)) :
    walkLen G (W₁ ++ W₂) = walkLen G W₁ + walkLen G W₂ := by
  simp [walkLen, List.map_append, List.sum_append]

theorem walkLen_nonneg (G : Graph) (hw : G.PosWeights) (W : List (Fin G.m × Bool)) :
    0 ≤ walkLen G W := by
  unfold walkLen
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨s, _, rfl⟩ := hx
  exact (hw s.1).le

theorem dist_symm (G : Graph) (u v : Fin G.n) :
    TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  unfold TZLevelsADO.dist
  congr 1
  ext c
  constructor
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W u v hW, by rw [walkLen_rev, hc]⟩
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W v u hW, by rw [walkLen_rev, hc]⟩

theorem lens_nonempty (G : Graph) (hc : G.Connected) (u v : Fin G.n) :
    {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c}.Nonempty := by
  obtain ⟨W, hW⟩ := hc.2 u v
  exact ⟨walkLen G W, W, hW, rfl⟩

theorem lens_bdd (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) :
    BddBelow {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c} := by
  refine ⟨0, ?_⟩
  rintro c ⟨W, _, rfl⟩
  exact walkLen_nonneg G hw W

theorem dist_le_len (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) (W : List (Fin G.m × Bool))
    (hW : IsWalk G u v W) : TZLevelsADO.dist G u v ≤ walkLen G W :=
  csInf_le (lens_bdd G hw u v) ⟨W, hW, rfl⟩

theorem dist_tri (G : Graph) (hw : G.PosWeights) (hc : G.Connected) (u v w : Fin G.n) :
    TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u v + TZLevelsADO.dist G v w := by
  have h1 : TZLevelsADO.dist G u w - TZLevelsADO.dist G v w ≤ TZLevelsADO.dist G u v := by
    refine le_csInf (lens_nonempty G hc u v) ?_
    rintro c ⟨W₁, hW₁, rfl⟩
    have h2 : TZLevelsADO.dist G u w - walkLen G W₁ ≤ TZLevelsADO.dist G v w := by
      refine le_csInf (lens_nonempty G hc v w) ?_
      rintro c ⟨W₂, hW₂, rfl⟩
      have := dist_le_len G hw u w _ (isWalk_append G W₁ W₂ u v w hW₁ hW₂)
      rw [walkLen_append] at this
      linarith
    linarith
  linarith

theorem distToSet_eq (G : Graph) (X : Finset (Fin G.n)) (u w : Fin G.n) (hw : w ∈ X)
    (h : ∀ x ∈ X, TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u x) :
    distToSet G X u = ((TZLevelsADO.dist G u w : ℝ) : WithTop ℝ) := by
  unfold distToSet
  exact le_antisymm (Finset.inf_le hw)
    (Finset.le_inf fun x hx => WithTop.coe_le_coe.2 (h x hx))

theorem hier_mono {G : Graph} {k : ℕ} (A : Hierarchy G k) {i j : ℕ} (h : i ≤ j) :
    A.A j ⊆ A.A i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp
  | succ t ih => exact (A.mono _).trans (ih (by omega))

end TZLib

end TZLevelsADO

namespace TZLevelsADO

namespace TZLib

theorem bunch_of {G : Graph} {k : ℕ} (A : Hierarchy G k) (u w : Fin G.n) (j : ℕ) (hj : j < k)
    (hw : w ∈ A.A j)
    (h : ((TZLevelsADO.dist G u w : ℝ) : WithTop ℝ) < distToSet G (A.A (j + 1)) u) :
    w ∈ bunch A u := by
  unfold bunch
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_range.2 hj, ?_⟩
  unfold bunchAt
  rw [Finset.mem_filter]
  exact ⟨hw, h⟩

theorem distToSet_pivot {G : Graph} {k : ℕ} (A : Hierarchy G k) (P : PivotChoice A) (i : ℕ)
    (hi : i < k) (u : Fin G.n) : distToSet G (A.A i) u = ((P.h i u : ℝ) : WithTop ℝ) :=
  distToSet_eq G _ u _ (P.mem i hi u) (P.min i hi u)

theorem lemma_2_main {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ}
    (A : Hierarchy G k) (P : PivotChoice A) (u v : Fin G.n) (i : ℕ) (hi1 : 1 ≤ i)
    (hik : i ≤ k - 1) (h : TZLevelsADO.dist G u v + P.h (i - 1) v < P.h i u) :
    P.p (i - 1) v ∈ bunch A u ∧
      TZLevelsADO.dist G u (P.p (i - 1) v) + TZLevelsADO.dist G (P.p (i - 1) v) v ≤
        2 * P.h i u - TZLevelsADO.dist G u v := by
  have hk := A.pos
  have hi : i < k := by omega
  have hi' : i - 1 < k := by omega
  have htri := dist_tri G hw hc u v (P.p (i - 1) v)
  have hsym := dist_symm G (P.p (i - 1) v) v
  have hh : P.h (i - 1) v = TZLevelsADO.dist G v (P.p (i - 1) v) := rfl
  refine ⟨?_, ?_⟩
  · refine bunch_of A u _ (i - 1) hi' (P.mem _ hi' v) ?_
    have e : i - 1 + 1 = i := by omega
    rw [e, distToSet_pivot A P i hi u]
    exact WithTop.coe_lt_coe.2 (by linarith)
  · rw [hsym, ← hh]
    linarith

end TZLib

end TZLevelsADO

open TZLevelsADO in
theorem solution {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} (A : Hierarchy G k)
    (P : PivotChoice A) (u v : Fin G.n) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    (h : dist G u v + P.h (i - 1) v < P.h i u) :
    P.p (i - 1) v ∈ bunch A u ∧
      dist G u (P.p (i - 1) v) + dist G (P.p (i - 1) v) v ≤ 2 * P.h i u - dist G u v :=
  TZLib.lemma_2_main hw hc A P u v i hi1 hik h

#print axioms solution
