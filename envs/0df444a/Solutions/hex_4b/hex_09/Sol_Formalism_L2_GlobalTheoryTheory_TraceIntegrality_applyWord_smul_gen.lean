-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.applyWord_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:38.812459+00:00
-- url     : https://prove2.me/submissions/8f2ebc36-d435-4f04-89b2-c4a96722824a

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_39.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowDiv_smul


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
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (w : List (Fin r × Fin r × ℕ)) (c : R)
    (f : MvPolynomial (Fin r × Fin n) R) : applyWord R w (c • f) = c • applyWord R w f := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change rowDiv R x.1 x.2.1 x.2.2 (applyWord R w (c • f)) = c • rowDiv R x.1 x.2.1 x.2.2 (applyWord R w f)
    rw [ih, Formalism.GradedWeylDivisibility.rowDiv_smul]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
