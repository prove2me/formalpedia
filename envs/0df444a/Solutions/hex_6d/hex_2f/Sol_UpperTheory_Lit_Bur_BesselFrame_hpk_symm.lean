-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BesselFrame.hpk_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:53:53.301729+00:00
-- url     : https://prove2.me/submissions/679908a3-29c0-4a0b-8c50-6ccf283e5d0e

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_86.hex_be.Thm_PI_HwUniqW_Hpk_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
namespace UpperTheory.Lit.Bur.BesselFrame
theorem _root_.solution {m r : ℕ} (i j : Fin (2 * r + m + 1)) :
    Formalism.QuantumDeterminants.Hpk m r j i = star (Formalism.QuantumDeterminants.Hpk m r i j) := by
  have h : (Formalism.QuantumDeterminants.Hpk m r)ᴴ = Formalism.QuantumDeterminants.Hpk m r := PI.HwUniqW.Hpk_conjTranspose
  conv_lhs => rw [← h]
  rfl
end UpperTheory.Lit.Bur.BesselFrame
