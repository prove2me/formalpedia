-- Prove2me | solution 1 for Nikodym.LowerBound.coeffProj_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:50:23.044138+00:00
-- url     : https://prove2.me/submissions/7ba3420a-1ad6-4a0f-a0e0-b160177251aa

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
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
theorem _root_.solution {π : K' →ₗ[K] K} (hπ : π 1 = 1) (f : MvPolynomial (Fin d) K) :
    coeffProj π (ι f) = f := by
  ext α
  rw [coeff_coeffProj, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul,
    mul_one]
end Nikodym.LowerBound
