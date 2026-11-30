-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Inh.mem_of_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:58:00.328535+00:00
-- url     : https://prove2.me/submissions/194d6369-3fe1-4ee2-bcdb-705f59dccf12

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Inh
theorem _root_.solution {S : Subalgebra ℤ F} {x : F} (hx : x ≠ 0) (hi : IsIntegral ℤ x) (h : x⁻¹ ∈ S) :
    x ∈ S := by
  obtain ⟨q, hq, h0⟩ := hi
  rcases Nat.eq_zero_or_pos q.natDegree with hd | hd
  · rw [hq.natDegree_eq_zero.mp hd] at h0; simp at h0
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = m + 1 := ⟨q.natDegree - 1, by omega⟩
  rw [Polynomial.eval₂_eq_sum_range, hm, Finset.sum_range_succ] at h0
  have hc : q.coeff (m + 1) = 1 := by rw [← hm]; exact hq.coeff_natDegree
  rw [hc, map_one, one_mul] at h0
  have : x = -∑ i ∈ Finset.range (m + 1), algebraMap ℤ F (q.coeff i) * x⁻¹ ^ (m - i) := by
    have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx
    apply mul_left_cancel₀ hxm
    rw [mul_neg, Finset.mul_sum, ← pow_succ, eq_neg_iff_add_eq_zero, add_comm, ← h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi'
    simp only [Nat.add_sub_cancel_left, pow_add, inv_pow]
    field_simp
  rw [this]
  exact neg_mem (Subalgebra.sum_mem _ fun i _ => mul_mem (S.algebraMap_mem _) (pow_mem h _))
end GlobalTheory.CompanionTheory.Ar.Flat.Inh
