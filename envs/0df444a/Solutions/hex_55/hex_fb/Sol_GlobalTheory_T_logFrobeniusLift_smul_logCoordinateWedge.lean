-- Prove2me | solution 1 for GlobalTheory.T.logFrobeniusLift_smul_logCoordinateWedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:57:01.957957+00:00
-- url     : https://prove2.me/submissions/34f11fcd-d66e-4ad5-934b-f602e87cf9b1

import Mathlib
import Definitions.hex_57.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFrobeniusLiftSmulLogCoordinateWedge
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFrobeniusLiftSmulLogCoordinateWedgeStatement
import Theorems.hex_78.hex_f9.Thm_GlobalTheory_cartierMap_smul_logWedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (p : ℕ) (n : ℕ) (x : Fin n → Kˣ) (γ : abelian₂ K →+* abelian₂ K), IsCartierMap p x γ → ∀ (c : K) (I : Finset (Fin n)), γ (c • logWedge x I) = c ^ p • logWedge x I := by
  first | exact @GlobalTheory.cartierMap_smul_logWedge | exact GlobalTheory.cartierMap_smul_logWedge | (intros; apply GlobalTheory.cartierMap_smul_logWedge <;> assumption)
end _root_.GlobalTheory.T
