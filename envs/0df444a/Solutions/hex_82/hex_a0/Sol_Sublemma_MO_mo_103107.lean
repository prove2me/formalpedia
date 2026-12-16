-- Prove2me | solution 1 for Sublemma.MO.mo_103107
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:57:54.166534+00:00
-- url     : https://prove2.me/submissions/2b4e8aca-2902-40a3-9efc-b17f0bb8f32b

import Mathlib.Algebra.MonoidAlgebra.Support
import Definitions.hex_33.hex_26.Def_Sublemma_Defs_mo_103107

set_option autoImplicit false

open Sublemma.Defs.mo_103107
open Problem

namespace Aux_mo_103107


lemma Tzero {k G : Type} [Field k] [Group G] (T : G → k) (hT : IsRightIntegral T) (g : G) (hg : g ≠ 1) :
    T g = 0 := by
  classical
  have := hT (fun a => if a = g then 1 else 0) g
  simpa [Ne.symm hg] using this

lemma Tlin_eq {k G : Type} [Field k] [Group G] [Fintype G] (T : G → k) (hT : IsRightIntegral T)
    (y : MonoidAlgebra k G) : Tlin T y = y.coeff 1 * T 1 := by
  unfold Tlin
  rw [Finset.sum_eq_single (1 : G)]
  · intro g _ hg
    rw [Tzero T hT g hg, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeff_conj {k G : Type} [Field k] [Group G] (g : G) (x : MonoidAlgebra k G) :
    (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ 1).coeff 1 = x.coeff 1 := by
  simp [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply]

end Aux_mo_103107

open Aux_mo_103107 in

theorem solution : ∀ (k G : Type) [Field k] [Group G] [Fintype G] (T : G → k), IsRightIntegral T →
    ∀ h x : MonoidAlgebra k G, Tlin T (ad h x) = eps h * Tlin T x := by
  intro k G _ _ _ T hT h x
  rw [Tlin_eq T hT, Tlin_eq T hT]
  unfold ad eps
  have hc : (∑ g : G, h.coeff g • (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ 1)).coeff 1
      = ∑ g : G, h.coeff g * x.coeff 1 := by
    rw [MonoidAlgebra.coeff_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun (g : G) _ => ?_)
    simp [coeff_conj]
  rw [hc, ← Finset.sum_mul, mul_assoc]
