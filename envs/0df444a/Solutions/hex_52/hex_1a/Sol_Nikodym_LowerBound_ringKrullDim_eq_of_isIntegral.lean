-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_eq_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:28:27.297499+00:00
-- url     : https://prove2.me/submissions/fbfd2940-0450-44a1-838b-13f4f312d9f4

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_06.hex_a2.Thm_Nikodym_LowerBound_ringKrullDim_le_of_isIntegral
import Theorems.hex_47.hex_3b.Thm_Nikodym_LowerBound_ringKrullDim_ge_of_isIntegral

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R :=
  le_antisymm ringKrullDim_le_of_isIntegral ringKrullDim_ge_of_isIntegral
end Nikodym.LowerBound
