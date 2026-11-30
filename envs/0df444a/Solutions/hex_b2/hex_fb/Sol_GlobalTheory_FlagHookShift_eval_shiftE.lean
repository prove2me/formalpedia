-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.eval_shiftE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:26:07.372712+00:00
-- url     : https://prove2.me/submissions/be432803-e068-4df3-b573-4a0c1e267d73

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) (a : ℝ) :
    (shiftE n).eval (C a) =
      aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (detE n) := by
  unfold shiftE detE
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, AlgHom.map_det]
  congr 1
  ext1 i c
  simp [add_comm]
end GlobalTheory.FlagHookShift
