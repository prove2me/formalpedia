-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isClosed_zeroSet_810ad2b926e3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:10.662421+00:00
-- url     : https://prove2.me/submissions/d9815b9c-75ed-4778-9b09-990b08cd61f1

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Complex
import Mathlib.RingTheory.Ideal.Span

set_option autoImplicit false

theorem solution {n : ℕ} (J : Ideal (MvPolynomial (Fin n) ℂ)) :
    IsClosed {x : Fin n → ℂ | ∀ p ∈ J, MvPolynomial.eval x p = 0} := by
  have hset : {x : Fin n → ℂ | ∀ p ∈ J, MvPolynomial.eval x p = 0} =
      ⋂ p ∈ J, {x : Fin n → ℂ | MvPolynomial.eval x p = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  apply isClosed_biInter
  intro p hp
  exact isClosed_eq p.continuous_eval continuous_const

#print axioms solution
