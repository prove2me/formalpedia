-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake.infString_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:09.580503+00:00
-- url     : https://prove2.me/submissions/edb5752c-fea0-44c9-9476-5f9f3f63dbd0

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Range
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SpehProductSatake
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake

theorem solution (n : ℕ) :
    infString n {0} = Finset.univ.val.map fun k : Fin n => ((n : ℂ) - 1) / 2 - (k : ℕ) := by
  have hmap : (Finset.univ : Finset (Fin n)).val.map Fin.val = Multiset.range n := by
    change ((Finset.univ : Finset (Fin n)).map Fin.valEmbedding).val = (Finset.range n).val
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  simp only [infString, Multiset.singleton_bind, zero_add]
  rw [← hmap, Multiset.map_map]
  rfl
