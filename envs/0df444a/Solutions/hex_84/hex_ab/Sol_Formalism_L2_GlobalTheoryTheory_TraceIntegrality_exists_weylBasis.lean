-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exists_weylBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:35.684557+00:00
-- url     : https://prove2.me/submissions/912e749a-39e6-49dd-b5d0-54430133f1c2

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Theorems.hex_ab.hex_4e.Thm_PI_SlopeSteps_muStd_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (N : ℕ) (ν : Fin N → ℕ) (hν : Antitone ν) :
    ∃ (r : ℕ) (_ : Basis (Fin r) ℤ (weyl ℤ N N le_rfl ν)), 0 < r := by
  obtain ⟨_, r, e, hr, -⟩ := PI.SlopeSteps.muStd_exists N ν hν
  exact ⟨r, e, hr⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
