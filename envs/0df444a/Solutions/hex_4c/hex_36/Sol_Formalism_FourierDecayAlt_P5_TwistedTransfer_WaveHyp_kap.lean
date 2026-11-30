-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.WaveHyp.kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:07:04.783889+00:00
-- url     : https://prove2.me/submissions/52f91989-5d4f-45c3-af1c-0f30e059a015

import Definitions.hex_27.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteMatrixTwoEntries
import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Theorems.hex_8b.hex_c6.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_mem_zfns
import Theorems.hex_36.hex_01.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_commute_io_io


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
namespace WaveHyp
theorem _root_.solution (hW : WaveHyp L st f fi s) : Commute (io f : SlopeTestRemainingChoices S A) (Fr.kapL L) := by
  obtain ⟨-, h1, h2, -, -, h5⟩ := mem_zfns L
  unfold Fr.kapL
  exact commute_io_io (((hW.fn _ h2).mul_right (hW.fn _ h1)).mul_right (hW.fn _ h5))
end WaveHyp
end Formalism.FourierDecayAlt.P5.TwistedTransfer
