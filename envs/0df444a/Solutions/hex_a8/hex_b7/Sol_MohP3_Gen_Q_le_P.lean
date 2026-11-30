-- Prove2me | solution 1 for MohP3.Gen.Q_le_P
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T21:56:32.725956+00:00
-- url     : https://prove2.me/submissions/112d8772-33ec-4fe2-9765-eb8d6a028a90

module
public import Mathlib
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Theorems.hex_cf.hex_32.Thm_MohP3_Gen_H1_mem_P
public import Theorems.hex_d8.hex_c8.Thm_MohP3_Gen_H2_mem_P

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)
namespace MohP3.Gen
theorem _root_.solution : Q x y z ≤ P x y z := by
  rw [Q, Ideal.span_le]
  rintro g (rfl | rfl)
  · exact H1_mem_P x y z
  · exact H2_mem_P x y z
end MohP3.Gen
