-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.indep_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:13.262449+00:00
-- url     : https://prove2.me/submissions/1625e5c5-ee2d-4cd0-9023-392b8ade4b81

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
namespace Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
theorem _root_.solution {d : ℕ} (hd : 0 < d) (P Q : ℤ)
    (h : (P : ℂ) + (Q : ℂ) * (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) = 0) : P = 0 ∧ Q = 0 := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  refine ⟨hre, ?_⟩
  rcases him with h1 | h1
  · exact h1
  · exact absurd h1 (by positivity)
end Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
