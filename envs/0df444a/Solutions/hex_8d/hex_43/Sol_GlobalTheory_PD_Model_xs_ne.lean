-- Prove2me | solution 1 for GlobalTheory.PD.Model.xs_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:30.943891+00:00
-- url     : https://prove2.me/submissions/1b5196e0-e72d-4323-b5d1-95cd29ca9214

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
namespace GlobalTheory.PD.Model
theorem _root_.solution (i : Fin (d + 1)) : xs k d i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [xs]
  · simp only [xs, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) k) (Fd k d))]
    exact MvPolynomial.X_ne_zero j
end GlobalTheory.PD.Model
