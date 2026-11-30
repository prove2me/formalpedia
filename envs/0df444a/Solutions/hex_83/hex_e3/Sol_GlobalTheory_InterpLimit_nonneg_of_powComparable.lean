-- Prove2me | solution 1 for GlobalTheory.InterpLimit.nonneg_of_powComparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:26.5611+00:00
-- url     : https://prove2.me/submissions/b2f8677e-1112-42bd-9997-723e66853529

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit
namespace GlobalTheory.InterpLimit
theorem _root_.solution {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ} {C : ℝ}
    (h₀ : IsPosFrame U H₀) (hr : ∀ z ∈ U, Real.exp 1 ≤ r z) (hc : PowComparable U r C H₀ H)
    {z : ι → ℂ} (hz : z ∈ U) (a : n) : 0 ≤ C := by
  have h1 : 1 < r z := lt_of_lt_of_le (by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith) (hr z hz)
  have hq : 0 < (form (H₀ z) (Pi.single a 1) (Pi.single a 1)).re := by
    have hpos := (h₀.posDef z hz).diag_pos (i := a)
    have e : form (H₀ z) (Pi.single a 1) (Pi.single a 1) = H₀ z a a := by
      simp [form, dotProduct, mulVec, Pi.single_apply]
    rw [e]
    exact (Complex.pos_iff.1 hpos).1
  obtain ⟨h1', h2'⟩ := hc z hz (Pi.single a 1)
  have h3 : r z ^ (-C) ≤ r z ^ C := le_of_mul_le_mul_right (h1'.trans h2') hq
  have := (Real.rpow_le_rpow_left_iff h1).1 h3
  linarith
end GlobalTheory.InterpLimit
