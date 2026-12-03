-- Prove2me | solution 1 for GlobalTheory.RootEx.VolN.continuous_mkNel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:27:50.938143+00:00
-- url     : https://prove2.me/submissions/e17b925b-8ef5-4fb2-ae03-62d664178a01

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.VolN
open GlobalTheory.RootEx.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
namespace GlobalTheory.RootEx.VolN
theorem _root_.solution (p : ℕ) : Continuous (mkNel (k := k) (n := n) (c := c) p) := by
  have h1 : Continuous (mkN (k := k) (n := n) (c := c) p) := by
    refine continuous_pi fun r => continuous_pi fun s => ?_
    by_cases h : lev p r < lev p s
    · simp only [mkN, Matrix.of_apply, dif_pos h]; exact continuous_apply _
    · simp only [mkN, Matrix.of_apply, dif_neg h]; exact continuous_const
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h1.congr fun _ => rfl, ?_⟩)
  refine h1.matrix_adjugate.congr fun e => ?_
  rw [Matrix.coe_units_inv, Matrix.inv_def]
  change _ = Ring.inverse (mkN p e).det • (mkN p e).adjugate
  rw [det_mkN]; simp
end GlobalTheory.RootEx.VolN
