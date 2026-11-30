-- Prove2me | solution 1 for FiniteMagmaE677.t222_affine_block_kernel_image
-- status  : ACCEPTED   (prove)
-- author  : @omegaestable
-- created : 2026-11-29T01:52:41.158137+00:00
-- url     : https://prove2.me/submissions/9f704bce-010a-4c41-8cd7-0f012c3474ff

import Definitions.hex_28.hex_99.Def_E677TheoremSeries
import Theorems.hex_c3.hex_66.Thm_FiniteMagmaE677_left_bijective

set_option autoImplicit false

universe u v

theorem solution
    {Q : Type u} {V : Type v} [Fintype Q] [Fintype V] [AddCommGroup V]
    (qop : Q → Q → Q)
    (A : Q → Q → V →+ V)
    (B : Q → Q → V ≃+ V)
    (c : Q → Q → V)
    (selected : Q → Q → Prop) :
    E677TheoremSeries.T222Conclusion qop A B c selected := by
  intro hE κ f r hfactor u v huv
  let op := E677TheoremSeries.T222BlockOperation qop A B c
  have hinj (z : Q × V) : Function.Injective (op z) :=
    (FiniteMagmaE677.left_bijective op hE z).1
  have collision {a a' b : Q × V} (hab : op a b = op a' b) : f a = f a' := by
    let ta := op (op a (op a b)) a
    let ta' := op (op a' (op a' b)) a'
    have hsolve : op (op a b) ta = b := by
      apply hinj a
      simpa [ta] using (hE (op a b) a).symm
    have hsolve' : op (op a' b) ta' = b := by
      apply hinj a'
      simpa [ta'] using (hE (op a' b) a').symm
    have hsolve'_same : op (op a b) ta' = b := by
      rw [hab]
      exact hsolve'
    have hta : ta = ta' := by
      apply hinj (op a b)
      exact hsolve.trans hsolve'_same.symm
    have hr : r ta = f a := by
      simpa [ta] using hfactor (op a (op a b)) a
    have hr' : r ta' = f a' := by
      simpa [ta'] using hfactor (op a' (op a' b)) a'
    rw [← hr, ← hr', hta]
  constructor
  · intro i h hker
    apply collision (b := (v, 0))
    change
      (qop u v, A u v (i + h) + B u v 0 + c u v) =
      (qop u v, A u v i + B u v 0 + c u v)
    simp [map_add, hker]
  · intro j h hh
    rcases hh with ⟨x, rfl⟩
    have heq : op (u, 0) (v, j + (B u v).symm (A u v x)) = op (u, x) (v, j) := by
      change
        (qop u v, A u v 0 + B u v (j + (B u v).symm (A u v x)) + c u v) =
        (qop u v, A u v x + B u v j + c u v)
      simp [map_add, add_comm, add_left_comm, add_assoc]
    calc
      f (v, j + (B u v).symm (A u v x)) =
          r (op (u, 0) (v, j + (B u v).symm (A u v x))) :=
        (hfactor (u, 0) (v, j + (B u v).symm (A u v x))).symm
      _ = r (op (u, x) (v, j)) := congrArg r heq
      _ = f (v, j) := hfactor (u, x) (v, j)
