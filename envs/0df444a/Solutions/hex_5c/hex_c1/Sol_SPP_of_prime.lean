-- Prove2me | solution 1 for SPP.of_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:14:04.299028+00:00
-- url     : https://prove2.me/submissions/10badfda-1a0c-423d-bdf8-d62f1214039a

import Mathlib
import Definitions.hex_d1.hex_d5.Def_MillerRabin_Mathlib_Data_Fintype_Units
import Definitions.hex_53.hex_2a.Def_MillerRabin_Mathlib_Algebra_Group_Subgroup_Lattice
import Definitions.hex_f3.hex_a3.Def_MillerRabin_FermatProbable
import Definitions.hex_6d.hex_fe.Def_MillerRabin_Lemmas
import Definitions.hex_70.hex_bd.Def_MillerRabin_Val2
import Definitions.hex_be.hex_66.Def_MillerRabin_StrongProbable
import Theorems.hex_27.hex_bf.Thm_SPP_of_fpp_of_mul_self_eq_one
import Theorems.hex_76.hex_61.Thm_FPP_of_prime


set_option autoImplicit false
open Nat
open SPP
namespace SPP
theorem _root_.solution {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    SPP p a :=
  of_fpp_of_mul_self_eq_one (FPP.of_prime ha) (fun _ ↦ mul_self_eq_one_iff.mp)
end SPP
