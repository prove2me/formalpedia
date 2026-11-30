-- Prove2me | solution 1 for WeylAlgebra.totalDegree_pderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:29.577838+00:00
-- url     : https://prove2.me/submissions/9783630e-4836-42c4-b04b-11e7c8c25ecd

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
namespace WeylAlgebra
theorem _root_.solution (i : σ) {S : Type*} [CommRing S] (P : MvPolynomial σ S) {d : ℕ}
    (hP : P.totalDegree ≤ d + 1) : (pderiv i P).totalDegree ≤ d := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hm' : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply (mem_support_iff.mp hm)
    rw [coeff_pderiv, h0, zero_mul]
  have := (le_totalDegree (mem_support_iff.mpr hm')).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    at this
  omega
end WeylAlgebra
