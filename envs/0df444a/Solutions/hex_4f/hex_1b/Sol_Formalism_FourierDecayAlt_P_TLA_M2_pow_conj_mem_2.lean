-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.pow_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:21.618424+00:00
-- url     : https://prove2.me/submissions/24e0f9be-4765-406b-b69d-6e8ed7f9143d

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {st : Start A} {X φ τ Wi W : SlopeTestRemainingChoices S A}
    (hstep : ∀ M ∈ dSpan st X φ τ, Wi * M * W ∈ dSpan st X φ τ) (N : ℕ) {M : SlopeTestRemainingChoices S A}
    (hM : M ∈ dSpan st X φ τ) : Wi ^ N * M * W ^ N ∈ dSpan st X φ τ := by
  induction N with
  | zero => simpa using hM
  | succ n ih =>
    have hn := hstep _ ih
    rw [pow_succ', pow_succ]
    simpa [mul_assoc] using hn
end Formalism.FourierDecayAlt.P.TLA.M2
