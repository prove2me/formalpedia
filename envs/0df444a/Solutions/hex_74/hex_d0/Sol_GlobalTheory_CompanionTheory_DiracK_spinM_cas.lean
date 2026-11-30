-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.spinM_cas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:21:20.105152+00:00
-- url     : https://prove2.me/submissions/8f675db2-d6e9-4efb-bf5d-dd2faefc7be9

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Theorems.hex_f3.hex_4c.Thm_GlobalTheory_CompanionTheory_DiracK_s_cas
import Theorems.hex_68.hex_ef.Thm_GlobalTheory_CompanionTheory_DiracK_cliff_hg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution (c : Fin n → Fin n → Matrix ι ι ℂ) (h : IsCliff c) :
    Formalism.REAL.Cas (spinM c) = (((n : ℂ) ^ 3 - n) / 4) • (1 : Matrix ι ι ℂ) :=
  s_cas (g := c) (cliff_hg h)
end GlobalTheory.CompanionTheory.DiracK
