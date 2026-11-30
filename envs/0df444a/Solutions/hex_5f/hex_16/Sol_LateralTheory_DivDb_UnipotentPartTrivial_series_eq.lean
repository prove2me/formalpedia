-- Prove2me | solution 1 for LateralTheory.DivDb.UnipotentPartTrivial.series_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:12.777464+00:00
-- url     : https://prove2.me/submissions/1514c125-cfd0-45bf-97a0-e1b9a311ce46

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_10.hex_56.Def_Development_EtaleCohomology_DivisorCycles_UnipotentPartTrivial
import Theorems.hex_01.hex_c2.Thm_LateralTheory_DivDb_UnipotentPartTrivial_pow_vanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnipotentPartTrivial
open LateralTheory.DivDb
namespace LateralTheory.DivDb.UnipotentPartTrivial
theorem _root_.solution {C : Type} [Field C] {N : ℕ} (E : Mat C N) (h : E * E = 0) (p : Fin N × Fin N) :
    PowerSeries.mk (fun k => ((k.factorial : C)⁻¹ • E ^ k) p.1 p.2)
      = ((Polynomial.C ((1 : Mat C N) p.1 p.2) + Polynomial.X * Polynomial.C (E p.1 p.2) : Polynomial C) :
          PowerSeries C) := by
  ext k
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [pow_vanish E h _ (by omega)]
    simp
end LateralTheory.DivDb.UnipotentPartTrivial
