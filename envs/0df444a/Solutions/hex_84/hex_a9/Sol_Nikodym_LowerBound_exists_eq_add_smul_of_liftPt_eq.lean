-- Prove2me | solution 1 for Nikodym.LowerBound.exists_eq_add_smul_of_liftPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:49.918687+00:00
-- url     : https://prove2.me/submissions/1a224661-3ab4-4df7-9341-34d6559c497e

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_d8.hex_03.Thm_Nikodym_LowerBound_liftPt_add
import Theorems.hex_36.hex_ea.Thm_Nikodym_LowerBound_liftPt_smul
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_a5.hex_56.Thm_Nikodym_LowerBound_liftPt_injective
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
variable {K}
namespace Nikodym.LowerBound
theorem _root_.solution {b v x : Fin d → F} (hv : v ≠ 0) {a : K}
    (h : liftPt x = liftPt b + a • liftPt (K := K) v) : ∃ a : F, x = b + a • v := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero hv
  have hi' : algebraMap F K (v i) ≠ 0 := (map_ne_zero _).mpr hi
  have ha : a = algebraMap F K ((x i - b i) / v i) := by
    have := congrFun h i
    simp only [liftPt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [map_div₀, map_sub, eq_div_iff hi', this]
    ring
  refine ⟨(x i - b i) / v i, liftPt_injective K ?_⟩
  rw [h, ha, liftPt_add, liftPt_smul]
end Nikodym.LowerBound
