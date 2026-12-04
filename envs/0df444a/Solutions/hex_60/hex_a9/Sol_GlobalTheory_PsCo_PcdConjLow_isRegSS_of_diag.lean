-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.isRegSS_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:30.90748+00:00
-- url     : https://prove2.me/submissions/88e0afae-05b3-469b-8844-8d18813f328e

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (s : UJ ε) (d : Fin n → ℂ)
    (hs : toM s = Matrix.diagonal d) (hd : Function.Injective d) : GlobalTheory.Orb.IsRegSS (GlobalTheory.Orb.ujMat ε s) := by
  have e : GlobalTheory.Orb.ujMat ε s = toM s := rfl
  rw [e, hs, GlobalTheory.Orb.IsRegSS, Matrix.charpoly_diagonal]
  exact (Polynomial.separable_prod_X_sub_C_iff').2 fun i _ j _ h => hd h
end GlobalTheory.PsCo.PcdConjLow
