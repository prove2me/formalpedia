-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.l_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:14.120163+00:00
-- url     : https://prove2.me/submissions/daee5655-f76d-4399-866e-464ee1036311

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
omit [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {L : LevelData A r} {f : FrameData S A} (hf : IsFrame L f) {Y : ℂ} (hY : Y ∈ f.inv)
    (hY1 : Y + 1 ∈ f.inv) : f.l L Y = f.xi Y * io L.GGi * (f.F * f.TT Y 1 0) * f.Fi := by
  have hG : (io L.GGi : SlopeTestRemainingChoices S A) * io L.GG = 1 := by
    rw [io, io, ← map_mul, L.GGi_GG, map_one]
  rw [hf.frame_l Y hY hY1]
  calc f.l L Y = (f.xi Y * ((io L.GGi * io L.GG) * f.x Y)) * f.l L Y * (f.F * f.Fi) := by
        rw [hG, one_mul, (hf.x_xi Y hY).2, hf.F_Fi, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NormalFormRelations
