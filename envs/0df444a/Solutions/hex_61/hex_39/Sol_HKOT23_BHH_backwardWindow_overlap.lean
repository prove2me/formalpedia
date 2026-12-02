-- Prove2me | solution 1 for HKOT23.BHH.backwardWindow_overlap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:23.685632+00:00
-- url     : https://prove2.me/submissions/bb0908a2-1cfd-49f3-a2ff-f8b9a02d99b4

import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (N width : ℕ) (j : Fin N) :
    (Finset.univ.filter (fun i => j ∈ HKOT23.BHH.backwardWindow N width i)).card ≤ width := by
  let s := Finset.univ.filter (fun i : Fin N => j ∈ HKOT23.BHH.backwardWindow N width i)
  have hmem (i : s) : j.val ≤ i.val.val ∧ i.val.val < j.val+width := by
    have h := (Finset.mem_filter.mp i.property).2
    simpa only [HKOT23.BHH.backwardWindow,Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_iff_val_le_val] using h
  let f : s → Fin width := fun i => ⟨i.val.val-j.val,by have := hmem i; omega⟩
  have hf : Function.Injective f := by
    intro i k h
    have he : i.val.val-j.val=k.val.val-j.val := congrArg Fin.val h
    have hi := hmem i
    have hk := hmem k
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
