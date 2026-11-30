-- Prove2me | solution 1 for Nikodym.LowerBound.map_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:02:22.691141+00:00
-- url     : https://prove2.me/submissions/bf61a172-3d43-446b-8840-592fc0e50593

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_4f.hex_00.Thm_Nikodym_LowerBound_pointIdeal_eq_span
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.coeff_coeffProj

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) :
    (pointIdeal x).map ι = pointIdeal (fun i ↦ algebraMap K K' (x i)) := by
  rw [pointIdeal_eq_span, pointIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp only [Function.comp_apply, map_sub, map_X, map_C]
end Nikodym.LowerBound
