-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StandardCharacterExists.wM_zero_cast
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:34:42.586954+00:00
-- url     : https://prove2.me/submissions/c88d63e4-e9cf-4132-a6a2-6d08ff2ed6a7

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Theorems.hex_21.hex_49.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_blk_lc
import Theorems.hex_c5.hex_39.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_wMat_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G Matrix MeasureTheory Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardCharacterExists
namespace Formalism.FourierDecayAlt.P.StandardCharacterExists
theorem _root_.solution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (B ρ : Fin n → ℂ) (σ : ℂ) (j : Fin n) :
    (wMat (n + 1) * Mcoord 0 X B ρ σ) 0 j.castSucc = ρ j := by
  rw [wMat_mul_apply, Fin.rev_zero, Mcoord, blk_lc]
end Formalism.FourierDecayAlt.P.StandardCharacterExists
