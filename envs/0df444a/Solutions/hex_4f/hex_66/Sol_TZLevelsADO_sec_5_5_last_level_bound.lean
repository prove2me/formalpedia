-- Prove2me | solution 1 for TZLevelsADO.sec_5_5_last_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:07:49.098434+00:00
-- url     : https://prove2.me/submissions/0ce15aa6-0751-4c18-a78c-ab2826068df9

import Mathlib
import Definitions.hex_e4.hex_cb.Def_TZLevelsADO_estimate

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

theorem last_in_bunch {G : Graph} {k : ℕ} (A : Hierarchy G k) (x w : Fin G.n)
    (hw : w ∈ A.A (k - 1)) : w ∈ bunch A x := by
  have hk := A.pos
  unfold bunch
  rw [Finset.mem_biUnion]
  refine ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
  unfold bunchAt
  rw [Finset.mem_filter]
  refine ⟨hw, ?_⟩
  have e : k - 1 + 1 = k := by omega
  rw [e, A.last]
  simp [distToSet]

theorem Htab_self {G : Graph} {k : ℕ} {A : Hierarchy G k} (P : PivotChoice A) (a : Fin G.n) :
    Htab P a a = 0 := by
  simp [Htab]

theorem last_bound {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ}
    (A : Hierarchy G k) (P : PivotChoice A) (u v : Fin G.n) :
    estimate P u v ≤
      (((2 * min (P.h (k - 1) u) (P.h (k - 1) v) + TZLevelsADO.dist G u v : ℝ)) :
        WithTop ℝ) := by
  have hk := A.pos
  have hk' : k - 1 < k := by omega
  let i : Fin k := ⟨k - 1, hk'⟩
  have hu : P.h (k - 1) u = TZLevelsADO.dist G u (P.p (k - 1) u) := rfl
  have hv : P.h (k - 1) v = TZLevelsADO.dist G v (P.p (k - 1) v) := rfl
  rcases le_total (P.h (k - 1) u) (P.h (k - 1) v) with h | h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
    refine (Finset.inf_le (last_in_bunch A v (P.p (k - 1) u) (P.mem _ hk' u))).trans ?_
    show ((TZLevelsADO.dist G u (P.p (k - 1) u) : ℝ) : WithTop ℝ) +
        Htab P (P.p (k - 1) u) (P.p (k - 1) u) +
        ((TZLevelsADO.dist G (P.p (k - 1) u) v : ℝ) : WithTop ℝ) ≤ _
    rw [Htab_self, add_zero, ← WithTop.coe_add]
    refine WithTop.coe_le_coe.2 ?_
    have t := dist_tri G hw hc (P.p (k - 1) u) u v
    have s := dist_symm G (P.p (k - 1) u) u
    linarith
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    refine (Finset.inf_le (last_in_bunch A u (P.p (k - 1) v) (P.mem _ hk' v))).trans ?_
    refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
    show ((TZLevelsADO.dist G u (P.p (k - 1) v) : ℝ) : WithTop ℝ) +
        Htab P (P.p (k - 1) v) (P.p (k - 1) v) +
        ((TZLevelsADO.dist G (P.p (k - 1) v) v : ℝ) : WithTop ℝ) ≤ _
    rw [Htab_self, add_zero, ← WithTop.coe_add]
    refine WithTop.coe_le_coe.2 ?_
    have t := dist_tri G hw hc u v (P.p (k - 1) v)
    have s := dist_symm G (P.p (k - 1) v) v
    linarith

end TZLib

end TZLevelsADO

open TZLevelsADO in
theorem solution {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} (A : Hierarchy G k)
    (P : PivotChoice A) (u v : Fin G.n) :
    estimate P u v ≤
      (((2 * min (P.h (k - 1) u) (P.h (k - 1) v) + dist G u v : ℝ)) : WithTop ℝ) :=
  TZLib.last_bound hw hc A P u v

#print axioms solution
