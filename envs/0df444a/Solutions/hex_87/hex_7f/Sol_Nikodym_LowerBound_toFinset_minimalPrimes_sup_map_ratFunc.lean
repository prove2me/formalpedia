-- Prove2me | solution 1 for Nikodym.LowerBound.toFinset_minimalPrimes_sup_map_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:51.450321+00:00
-- url     : https://prove2.me/submissions/0e764a05-8ec9-4998-8cf8-78376abde148

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_0b.hex_01.Thm_Nikodym_LowerBound_minimalPrimes_map_ratFunc
import Theorems.hex_da.hex_8b.Thm_Nikodym_LowerBound_map_sup_span_singleton
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.coeff_coeffProj
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K))
    (g : MvPolynomial (Fin d) K) :
    (finite_minimalPrimes_sup (RatFunc K) (I.map ι) (ι g)).toFinset =
      (finite_minimalPrimes_sup K I g).toFinset.image (Ideal.map ι) := by
  ext q
  simp only [Set.Finite.mem_toFinset, Finset.mem_image]
  rw [map_sup_span_singleton, minimalPrimes_map_ratFunc, Set.mem_image]
end Nikodym.LowerBound
