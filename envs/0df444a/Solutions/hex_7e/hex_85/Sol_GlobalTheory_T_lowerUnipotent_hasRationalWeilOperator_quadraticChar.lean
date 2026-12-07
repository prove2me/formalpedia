-- Prove2me | solution 1 for GlobalTheory.T.lowerUnipotent_hasRationalWeilOperator_quadraticChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:10.162077+00:00
-- url     : https://prove2.me/submissions/c4bace8f-7f4a-4811-9461-ad0d20071f07

import Mathlib
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_36.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticChStatement
import Theorems.hex_b4.hex_d5.Thm_GlobalTheory_RatWeilUnip_hasOp_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b : Matrix κ κ F), bᵀ = b →
    HasOp ψ (Matrix.fromBlocks 1 0 b 1) := by
  first | exact @GlobalTheory.RatWeilUnip.hasOp_unip | exact GlobalTheory.RatWeilUnip.hasOp_unip | (intros; apply GlobalTheory.RatWeilUnip.hasOp_unip <;> assumption)
end _root_.GlobalTheory.T
