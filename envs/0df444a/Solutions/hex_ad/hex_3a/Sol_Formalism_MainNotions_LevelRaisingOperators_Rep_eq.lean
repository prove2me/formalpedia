-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Rep.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:54:38.064214+00:00
-- url     : https://prove2.me/submissions/3f212293-68e1-43a5-964d-5c7421eea3c2

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators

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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (Fin m → ℂ)}
namespace Formalism.MainNotions.LevelRaisingOperators
namespace Rep
theorem _root_.solution {O O' : Op m E} {a a' : Module.End ℂ (SmU U E)} (h : Rep U O a) (h' : Rep U O' a')
    (e : a = a') {φ : (Fin m → ℂ) → E} (hφ : ContDiffOn ℝ ∞ φ U) {x : Fin m → ℂ} (hx : x ∈ U) :
    O φ x = O' φ x := by
  classical
  let μ : SmU U E := ⟨U.indicator φ, hφ.congr (fun y hy => Set.indicator_of_mem hy _),
    fun y hy => Set.indicator_of_notMem hy _⟩
  have hμ : ∀ y ∈ U, φ y = μ.1 y := fun y hy => (Set.indicator_of_mem hy _).symm
  rw [h φ μ hμ x hx, h' φ μ hμ x hx, e]
end Rep
end Formalism.MainNotions.LevelRaisingOperators
