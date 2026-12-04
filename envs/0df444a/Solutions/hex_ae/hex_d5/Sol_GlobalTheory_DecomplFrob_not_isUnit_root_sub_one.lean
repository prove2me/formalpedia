-- Prove2me | solution 1 for GlobalTheory.DecomplFrob.not_isUnit_root_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:51:55.178514+00:00
-- url     : https://prove2.me/submissions/ae18614f-01e0-4878-bed2-fa8a3ed37bb2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_f6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltSeparatedCompleteEpsilonRootSubOne
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_fd.hex_b4.Thm_GlobalTheory_TiltComplete_tilt_separated_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DecomplFrob
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.DecomplFrob
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) :
    ¬ IsUnit (AI.εroot s - 1) := fun h =>
  one_ne_zero ((GlobalTheory.TiltComplete.tilt_separated_complete l P AI s).1 1
    fun m => (h.pow m).dvd)
end GlobalTheory.DecomplFrob
