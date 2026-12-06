-- Prove2me | solution 1 for CompactRouting.Labeled.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:06:21.061591+00:00
-- url     : https://prove2.me/submissions/1cd3aafe-bd73-42bc-b5f5-7ff43dbce633

import Mathlib
import Definitions.hex_fd.hex_f3.Def_CompactRouting_Labeled_Scheme
import Definitions.hex_34.hex_88.Def_CompactRouting_Labeled_Clusters

open TZLevelsADO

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

namespace CompactRouting.Labeled

namespace L5Proof

open TZLevelsADO.TZLib

theorem key (G : Graph) (k : ℕ) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (hp : IsPivots A p) (u : Fin G.n) :
    ∀ d i, i + d + 1 = k →
      ∃ j, i ≤ j ∧ j < k ∧ p i u = p j u ∧ p j u ∈ A.A j ∧
        distToSet G (A.A i) u = ((TZLevelsADO.dist G u (p j u) : ℝ) : WithTop ℝ)
  | 0, i, hi => by
    have hik : i = k - 1 := by omega
    obtain ⟨⟨hm, hmin⟩, _⟩ := hp u
    subst hik
    exact ⟨k - 1, le_rfl, by omega, rfl, hm, distToSet_eq G _ u _ hm hmin⟩
  | d + 1, i, hi => by
    obtain ⟨_, hrest⟩ := hp u
    obtain ⟨heq, hne⟩ := hrest i (by omega)
    by_cases hc : distToSet G (A.A i) u = distToSet G (A.A (i + 1)) u
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := key G k A p hp u d (i + 1) (by omega)
      exact ⟨j, by omega, hj2, (heq hc).trans hj3, hj4, hc.trans hj5⟩
    · obtain ⟨hm, hmin⟩ := hne hc
      exact ⟨i, le_rfl, by omega, rfl, hm, distToSet_eq G (A.A i) u (p i u) hm hmin⟩

theorem main (G : Graph) (hW : G.PosWeights) (hC : G.Connected) (k : ℕ) (A : Hierarchy G k)
    (p : ℕ → Fin G.n → Fin G.n) (hp : IsPivots A p) (i : ℕ) (hi : i < k) (u v : Fin G.n)
    (h : (((TZLevelsADO.dist G u v + height A i u : ℝ)) : WithTop ℝ) <
      distToSet G (A.A (i + 1)) v) :
    v ∈ cluster A (p i u) := by
  obtain ⟨j, hij, hjk, hpj, hmem, hdj⟩ := key G k A p hp u (k - 1 - i) i (by omega)
  have hheight : height A i u = TZLevelsADO.dist G u (p j u) := by
    unfold height
    rw [hdj]
    rfl
  rw [hpj]
  unfold cluster clusterAt clusterOf
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have htri := dist_tri G hW hC (p j u) u v
  rw [dist_symm G (p j u) u] at htri
  have hjl : j ≤ topLevel A (p j u) := by
    unfold topLevel
    exact Nat.le_findGreatest (by omega) hmem
  have hsub : A.A (topLevel A (p j u) + 1) ⊆ A.A (i + 1) := hier_mono A (by omega)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h (Finset.inf_mono hsub))
  rw [hheight]
  exact WithTop.coe_le_coe.2 (by linarith)

end L5Proof

end CompactRouting.Labeled

open TZLevelsADO CompactRouting.Labeled in
theorem solution (G : Graph) (hS : IsSimple G) (hW : G.PosWeights) (hC : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n) (hp : IsPivots A p) :
    ∀ i < k, ∀ u v : Fin G.n,
      (((dist G u v + height A i u : ℝ)) : WithTop ℝ) < distToSet G (A.A (i + 1)) v →
        v ∈ cluster A (p i u) :=
  fun i hi u v h => L5Proof.main G hW hC k A p hp i hi u v h

#print axioms solution
