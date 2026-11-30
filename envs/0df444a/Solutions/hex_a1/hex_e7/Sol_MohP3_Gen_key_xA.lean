-- Prove2me | solution 1 for MohP3.Gen.key_xA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:26:10.988324+00:00
-- url     : https://prove2.me/submissions/d16e70bf-df2b-4207-9c0b-5a2af911c2fd

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Theorems.hex_19.hex_b6.Thm_MohP3_Gen_key_xA_0
public import Theorems.hex_94.hex_a8.Thm_MohP3_Gen_key_xA_1
public import Theorems.hex_32.hex_06.Thm_MohP3_Gen_key_xA_2
public import Theorems.hex_97.hex_32.Thm_MohP3_Gen_key_xA_3
public import Theorems.hex_31.hex_6d.Thm_MohP3_Gen_key_xA_4
public import Theorems.hex_95.hex_1e.Thm_MohP3_Gen_key_xA_5
public import Theorems.hex_f0.hex_d2.Thm_MohP3_Gen_key_xA_6
public import Theorems.hex_7e.hex_a1.Thm_MohP3_Gen_key_xA_7

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)
namespace MohP3.Gen
theorem _root_.solution (i : Fin 8) :
    (18 : A) * (x * hh x y z i) =
      (∑ j, qxA y i j * hh x y z j) + ∑ j, wxA x y z i j * ff x y z j := by
  fin_cases i
  exacts [key_xA_0 x y z, key_xA_1 x y z, key_xA_2 x y z, key_xA_3 x y z,
    key_xA_4 x y z, key_xA_5 x y z, key_xA_6 x y z, key_xA_7 x y z]
end MohP3.Gen
