-- Prove2me | solution 2 for MohP3.HilbertBurch.augment_submatrix_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:12.158033+00:00
-- url     : https://prove2.me/submissions/e7375572-7eed-44fc-9f0d-3006b6f3bc8e

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Mathlib
public import Definitions.hex_0f.hex_db.Def_MohP3_HilbertBurch
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open MohP3 MohP3.HilbertBurch
open Matrix
variable {S : Type*} [CommRing S]
omit [CommRing S]
theorem solution (a : Fin 4 → S) (Φ : Matrix (Fin 4) (Fin 3) S) (i : Fin 4) :
    (augment a Φ).submatrix i.succAbove Fin.succ = Φ.submatrix i.succAbove id := by 
  rfl
