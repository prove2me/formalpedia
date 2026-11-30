-- Prove2me | solution 1 for GlobalTheory.Tw.CentralizerAdjoin.dm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T21:42:25.211904+00:00
-- url     : https://prove2.me/submissions/27c9461e-185f-469b-8e1d-c1469daa51a5

import Mathlib
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemCentIffTwConj
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Tw Matrix Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Tw GlobalTheory.Tw.CentralizerAdjoin
variable {n : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.Tw.CentralizerAdjoin
theorem _root_.solution (a : DualNumber R) (U V : Matrix (Fin n) (Fin n) R) :
    a • dm U V = dm (a.fst • U) (a.fst • V + a.snd • U) := by
  ext i j : 1
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [dm]
  · simp [dm, mul_comm]
end GlobalTheory.Tw.CentralizerAdjoin
