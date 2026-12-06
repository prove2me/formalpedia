-- Prove2me | solution 2 for GlobalTheory.T.negTranspose_fockSecondAction_quadratic_mod_coinvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:35.423401+00:00
-- url     : https://prove2.me/submissions/33d90ba1-fe2e-4f58-adcd-25450283d15a

import Mathlib
import Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvariStatement
import Theorems.hex_ed.hex_d1.Thm_GlobalTheory_HoweR_QuadT_negT_fockAct2_quad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), ∃ α β : ℂ, ∀ a b f, qop (negT (units (fockAct2 P Q R S))) α β a b f ∈ coinv P Q R S x := by
  first | exact @GlobalTheory.HoweR.QuadT.negT_fockAct2_quad | exact GlobalTheory.HoweR.QuadT.negT_fockAct2_quad | (intros; apply GlobalTheory.HoweR.QuadT.negT_fockAct2_quad <;> assumption)
end _root_.GlobalTheory.T
