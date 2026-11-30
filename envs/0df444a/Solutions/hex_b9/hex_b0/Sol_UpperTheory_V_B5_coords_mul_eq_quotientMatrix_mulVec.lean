-- Prove2me | solution 1 for UpperTheory.V.B5.coords_mul_eq_quotientMatrix_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:54.320793+00:00
-- url     : https://prove2.me/submissions/328cc831-bf61-4da8-a116-086ee96b43af

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_e3.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Mulvec
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_10.hex_d7.Thm_UpperTheory_V_B5_sum_rep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
private theorem coeff_mul_sum {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Fintype Γ]
    (z w : MonoidAlgebra A Γ) (g : Γ) : (z * w).coeff g = ∑ h, z.coeff (g * h⁻¹) * w.coeff h := by
  rw [MonoidAlgebra.mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp
end

set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ z w : MonoidAlgebra A Γ, coord c ε (z * w) = (mat c ε z).mulVec (coord c ε w) := by
  intro A _ Γ _ _ c ε hc hc1 hε z w
  haveI := Fintype.ofFinite Γ
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hεA : (ε : A) * ε = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) hε
  funext i
  simp only [coord, Matrix.mulVec, dotProduct, mat, Matrix.of_apply, coeff_mul_sum]
  rw [sum_rep hc hc1, sum_rep hc hc1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : rep i * (c * rep j)⁻¹ = c * (rep i * (rep j)⁻¹) := by
    rw [mul_inv, hci, mul_left_comm]
  have e2 : c * rep i * (c * rep j)⁻¹ = rep i * (rep j)⁻¹ := by
    rw [mul_inv, hci, mul_mul_mul_comm, hc, one_mul]
  have e3 : c * rep i * (rep j)⁻¹ = c * (rep i * (rep j)⁻¹) := mul_assoc _ _ _
  rw [e2, e1, e3]
  linear_combination (-(z.coeff (c * (rep i * (rep j)⁻¹)) * w.coeff (c * rep j))) * hεA
end UpperTheory.V.B5
