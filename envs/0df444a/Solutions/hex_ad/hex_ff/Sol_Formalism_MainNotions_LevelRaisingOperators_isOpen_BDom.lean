-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.isOpen_BDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:13.946052+00:00
-- url     : https://prove2.me/submissions/07a89b36-c711-4217-9092-967e48fcd9e9

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_c0.hex_21.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_isOpen_omX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) : IsOpen (BDom k r z z') := by
  have h : BDom k r z z' = OmX (r + 1) ∩ {x | Tz k r z * Tz k r z' < Complex.normSq (zOf x)} := rfl
  rw [h]
  exact (Formalism.QuantumDeterminants.WirtingerDerivatives.isOpen_omX (r + 1)).inter
    (isOpen_lt continuous_const (Complex.continuous_normSq.comp (continuous_apply (Fin.last r))))
end Formalism.MainNotions.LevelRaisingOperators
