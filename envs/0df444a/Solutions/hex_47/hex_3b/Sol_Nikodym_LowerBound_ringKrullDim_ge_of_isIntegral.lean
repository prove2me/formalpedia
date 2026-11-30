-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_ge_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:15:16.446952+00:00
-- url     : https://prove2.me/submissions/0aaa5e6e-e0f9-4537-864e-e7f4d4beb3ea

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_65.hex_31.Thm_Nikodym_LowerBound_exists_ltSeries_length_eq_of_isIntegral

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l ↦ ?_
  obtain ⟨L, hL, -⟩ := exists_ltSeries_length_eq_of_isIntegral (S := S) l
  exact le_iSup_of_le L (by rw [hL])
end Nikodym.LowerBound
