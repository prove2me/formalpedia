-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.re_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:23:01.043922+00:00
-- url     : https://prove2.me/submissions/117afacd-815c-4873-a5f1-abce810e2f9f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} (p : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) :
    (((fun i => (p i : ℂ)) ᵥ* τ) j).re = (p ᵥ* τ.map Complex.re) j := by
  simp [vecMul, dotProduct, Complex.re_sum]
end GlobalTheory.SympFlatChange
