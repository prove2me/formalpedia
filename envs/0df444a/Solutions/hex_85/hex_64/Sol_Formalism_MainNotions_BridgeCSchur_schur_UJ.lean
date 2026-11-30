-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.schur_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:24:03.895656+00:00
-- url     : https://prove2.me/submissions/f47d4d28-f364-4c93-b3a0-6d9f208d0725

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_BridgeCSchur_schur_orth
import Theorems.hex_8b.hex_b7.Thm_Formalism_MainNotions_BridgeCSchur_sqRep_of
import Theorems.hex_ff.hex_05.Thm_Formalism_MainNotions_BridgeCSchur_irr_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hN : Nontrivial H)
    (hU : IsURepOn (UJset ε) σ) (hI : IsIrredOn (UJset ε) σ) (hS : IsSqIntOn ε σ) :
    ∃ d : ℝ, IsFdeg (Formalism.REAL.muG ε) σ d := by
  haveI := hN
  haveI : (Formalism.REAL.muG ε).IsMulLeftInvariant := by
    first
    | infer_instance
    | (unfold Formalism.REAL.muG; infer_instance)
  haveI : (Formalism.REAL.muG ε).IsOpenPosMeasure := by
    first
    | infer_instance
    | (unfold Formalism.REAL.muG; infer_instance)
  obtain ⟨d, hd, hrel⟩ := schur_orth (μ := Formalism.REAL.muG ε) (sqRep_of hU hS) (irr_of hI)
  exact ⟨d, hd, hrel⟩
end Formalism.MainNotions.BridgeCSchur
