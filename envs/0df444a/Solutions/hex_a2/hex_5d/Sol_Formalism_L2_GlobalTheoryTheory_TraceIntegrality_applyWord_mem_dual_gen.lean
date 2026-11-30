-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.applyWord_mem_dual_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:32.607663+00:00
-- url     : https://prove2.me/submissions/3b3eb1fd-48a2-48df-89bd-afe82d0a075d

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_2c.hex_80.Thm_Formalism_GradedWeylDivisibility_dualWeylModuleRowDividedPowerStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ} (σ : Fin n → ℕ) (w : List (Fin n × Fin n × ℕ))
    (f : MvPolynomial (Fin n × Fin n) R) (hf : f ∈ dualWeyl R n n σ) : applyWord R w f ∈ dualWeyl R n n σ := by
  induction w with
  | nil => exact hf
  | cons x w ih => exact Formalism.GradedWeylDivisibility.dualWeylModuleRowDividedPowerStable R n n σ _ _ _ _ ih
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
