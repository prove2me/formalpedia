-- Prove2me | solution 1 for TZLevelsADO.sec_5_2_estimate_ge_dist
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:07:47.607965+00:00
-- url     : https://prove2.me/submissions/f52aea27-6531-421c-82d9-896f657e7fc0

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

theorem dist_self_le (G : Graph) (hw : G.PosWeights) (a : Fin G.n) :
    TZLevelsADO.dist G a a ≤ 0 := by
  have := dist_le_len G hw a a [] (by simp [IsWalk])
  simpa [walkLen] using this

theorem dist_le_wt (G : Graph) (hw : G.PosWeights) (s : Fin G.m × Bool) :
    TZLevelsADO.dist G (G.tail s) (G.head s) ≤ G.wt s.1 := by
  have := dist_le_len G hw (G.tail s) (G.head s) [s] ⟨rfl, rfl⟩
  simpa [walkLen] using this

theorem Htab_ge {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} {A : Hierarchy G k}
    (P : PivotChoice A) (a b : Fin G.n) :
    ((TZLevelsADO.dist G a b : ℝ) : WithTop ℝ) ≤ Htab P a b := by
  unfold Htab
  split_ifs with hab
  · subst hab
    exact WithTop.coe_le_coe.2 (dist_self_le G hw a)
  · refine Finset.le_inf fun q _ => ?_
    split_ifs with hq
    · refine WithTop.coe_le_coe.2 ?_
      obtain ⟨_, hq⟩ := hq
      set x := G.tail q.1
      set y := G.head q.1
      have h1 : P.h q.2.1 x = TZLevelsADO.dist G x (P.p q.2.1 x) := rfl
      have h2 := dist_le_wt G hw q.1
      have hs := dist_symm G x (P.p q.2.1 x)
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have t1 := dist_tri G hw hc (P.p q.2.1 x) x y
        have t2 := dist_tri G hw hc (P.p q.2.1 x) y q.2.2
        linarith
      · have t1 := dist_tri G hw hc (P.p q.2.1 x) x y
        have t2 := dist_tri G hw hc (P.p q.2.1 x) y q.2.2
        have hs2 := dist_symm G q.2.2 (P.p q.2.1 x)
        linarith
    · exact le_top

theorem term_ge {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} {A : Hierarchy G k}
    (P : PivotChoice A) (u a b v : Fin G.n) :
    ((TZLevelsADO.dist G u v : ℝ) : WithTop ℝ) ≤
      ((TZLevelsADO.dist G u a : ℝ) : WithTop ℝ) + Htab P a b +
        ((TZLevelsADO.dist G b v : ℝ) : WithTop ℝ) := by
  have t1 := dist_tri G hw hc u a v
  have t2 := dist_tri G hw hc a b v
  calc ((TZLevelsADO.dist G u v : ℝ) : WithTop ℝ)
      ≤ ((TZLevelsADO.dist G u a + TZLevelsADO.dist G a b + TZLevelsADO.dist G b v : ℝ) :
          WithTop ℝ) := WithTop.coe_le_coe.2 (by linarith)
    _ = ((TZLevelsADO.dist G u a : ℝ) : WithTop ℝ) + ((TZLevelsADO.dist G a b : ℝ) : WithTop ℝ) +
          ((TZLevelsADO.dist G b v : ℝ) : WithTop ℝ) := by push_cast; rfl
    _ ≤ _ := by
      gcongr
      exact Htab_ge hw hc P a b

theorem est_ge {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} (A : Hierarchy G k)
    (P : PivotChoice A) (u v : Fin G.n) :
    ((TZLevelsADO.dist G u v : ℝ) : WithTop ℝ) ≤ estimate P u v := by
  unfold estimate
  refine le_min ?_ ?_
  · exact Finset.le_inf fun i _ => Finset.le_inf fun w _ => term_ge hw hc P u _ _ v
  · exact Finset.le_inf fun z _ => Finset.le_inf fun j _ => term_ge hw hc P u _ _ v

end TZLib

end TZLevelsADO

open TZLevelsADO in
theorem solution {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} (A : Hierarchy G k)
    (P : PivotChoice A) (u v : Fin G.n) :
    ((dist G u v : ℝ) : WithTop ℝ) ≤ estimate P u v :=
  TZLib.est_ge hw hc A P u v

#print axioms solution
