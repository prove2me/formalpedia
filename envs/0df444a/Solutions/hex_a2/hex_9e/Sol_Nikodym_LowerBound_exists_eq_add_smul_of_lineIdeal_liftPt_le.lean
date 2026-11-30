-- Prove2me | solution 1 for Nikodym.LowerBound.exists_eq_add_smul_of_lineIdeal_liftPt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:04:39.523612+00:00
-- url     : https://prove2.me/submissions/3d843194-56fa-43f4-b9a7-66fcab0fddc7

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_36.hex_fa.Thm_Nikodym_LowerBound_exists_eq_add_smul_of_lineIdeal_le_pointIdeal
import Theorems.hex_fe.hex_3c.Thm_Nikodym_LowerBound_liftPt_ne_zero
import Theorems.hex_84.hex_a9.Thm_Nikodym_LowerBound_exists_eq_add_smul_of_liftPt_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
variable {K}
namespace Nikodym.LowerBound
theorem _root_.solution {b v x : Fin d → F} (hv : v ≠ 0)
    (h : lineIdeal (liftPt (K := K) b) (liftPt v) ≤ pointIdeal (liftPt x)) :
    ∃ a : F, x = b + a • v := by
  obtain ⟨a, ha⟩ := exists_eq_add_smul_of_lineIdeal_le_pointIdeal _ (liftPt_ne_zero hv) h
  exact exists_eq_add_smul_of_liftPt_eq hv ha
end Nikodym.LowerBound
