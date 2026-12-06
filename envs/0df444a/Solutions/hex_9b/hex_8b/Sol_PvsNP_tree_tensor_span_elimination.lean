-- Prove2me | solution 1 for PvsNP.tree_tensor_span_elimination
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:33:15.788531+00:00
-- url     : https://prove2.me/submissions/80501994-9bd0-4829-bbb1-6934c9249a34

import Mathlib

theorem solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (tree : BinaryTree (Set V ⊕ (Set (V →ₗ[K] V) ⊕ Set (V →ₗ[K] V →ₗ[K] V)))) :
    let outcomes := BinaryTree.rec (motive := fun _ => Set V) ∅
      (fun op _ _ left right =>
        op.elim id (fun other => other.elim
          (fun maps => ⋃ (f : V →ₗ[K] V) (_ : f ∈ maps), f '' left)
          (fun maps => ⋃ (f : V →ₗ[K] V →ₗ[K] V) (_ : f ∈ maps), Set.image2 (fun l r => f l r) left right))) tree
    let summary := BinaryTree.rec (motive := fun _ => Submodule K V) ⊥
      (fun op _ _ left right =>
        op.elim (Submodule.span K) (fun other => other.elim
          (fun maps => ⨆ f ∈ maps, left.map f)
          (fun maps => ⨆ f ∈ maps, Submodule.map₂ f left right))) tree
    summary = Submodule.span K outcomes := by   induction tree with
  | nil => exact Submodule.span_empty.symm
  | node op left right ihLeft ihRight =>
      rcases op with source | (maps | maps)
      · rfl
      · simp only [Sum.elim_inr, Sum.elim_inl,
          Submodule.span_iUnion, ← Submodule.map_span, ihLeft]
      · simp only [Sum.elim_inr, Submodule.span_iUnion,
          ← Submodule.map₂_span_span, ihLeft, ihRight]
