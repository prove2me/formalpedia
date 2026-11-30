-- Prove2me | solution 1 for GlobalTheory.PsiBasis.eq_of_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:16.260831+00:00
-- url     : https://prove2.me/submissions/170985fc-c3bf-41dc-978c-f588546bed6d

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Theorems.hex_74.hex_40.Thm_GlobalTheory_PsiBasis_comp_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
variable (l : ℕ) (hl : 0 < l) (φ : k⸨X⸩ →+* k⸨X⸩)
  (hφ : ∀ (x : k⸨X⸩) (m : ℤ), (φ x).coeff m = if (l : ℤ) ∣ m then x.coeff (m / l) else 0)
include hl hφ
namespace GlobalTheory.PsiBasis
theorem _root_.solution {y z : k⸨X⸩} (h : ∀ i < l, comp l hl i y = comp l hl i z) : y = z := by
  ext m
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have h0 := Int.emod_nonneg m hl'.ne'
  have h1 := Int.emod_lt_of_pos m hl'
  have := congrArg (fun w => w.coeff (m / l)) (h (m % l).toNat (by omega))
  simp only [comp_coeff] at this
  rw [Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod] at this
  exact this
end GlobalTheory.PsiBasis
