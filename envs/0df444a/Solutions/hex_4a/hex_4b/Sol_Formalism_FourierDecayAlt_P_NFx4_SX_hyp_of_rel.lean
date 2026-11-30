-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.hyp_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:27.008132+00:00
-- url     : https://prove2.me/submissions/6c8dd767-c82a-4af5-b821-d7fb1f96d95f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (d : Q.NFData P A) (h : d.Rel) : Hyp d := by
  obtain ⟨h1, h2, -, h4, -, h6⟩ := h
  refine ⟨h1, fun f => ⟨h2 f _ (by simp), h2 f _ (by simp), h2 f _ (by simp [R.LevelData.fns]),
    h2 f _ (by simp [R.LevelData.fns]), h2 f _ (by simp [R.LevelData.fns]), h2 f _ (by simp [R.LevelData.fns])⟩, h4, h6⟩
end Formalism.FourierDecayAlt.P.NFx4.SX
