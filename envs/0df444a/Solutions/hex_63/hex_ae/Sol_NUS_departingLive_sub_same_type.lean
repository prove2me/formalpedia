-- Prove2me | solution 1 for NUS.departingLive_sub_same_type
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:30:30.228551+00:00
-- url     : https://prove2.me/submissions/39c255d2-8ecc-4492-a3fd-43cad4d32ba8

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    (i j j' : V) (ν : Multiset V) :
    departingLive i j ν - departingLive i j' ν =
      Pi.single j 1 - Pi.single j' 1 := by
  ext v
  simp only [departingLive, Pi.add_apply, Pi.sub_apply]
  ring
end NUS
