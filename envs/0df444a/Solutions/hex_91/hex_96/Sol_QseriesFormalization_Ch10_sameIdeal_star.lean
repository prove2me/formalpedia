-- Prove2me | solution 1 for QseriesFormalization.Ch10.sameIdeal_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:09.009779+00:00
-- url     : https://prove2.me/submissions/d4a59b7e-d717-43d6-944f-ade06ca4827c

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_47.hex_ba.Thm_QseriesFormalization_Ch10_sameIdeal_iff_exists_norm_one_mul
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_4b.hex_e4.Thm_QseriesFormalization_Ch10_PhiInt_star_mul


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {x y : PhiInt} (h : sameIdeal x y) :
    sameIdeal (PhiInt.star x) (PhiInt.star y) := by
  rw [sameIdeal_iff_exists_norm_one_mul] at h ⊢
  rcases h with ⟨u, hu, rfl⟩
  refine ⟨PhiInt.star u, by rw [PhiInt.norm_star, hu], ?_⟩
  exact PhiInt.star_mul u x
end QseriesFormalization.Ch10
