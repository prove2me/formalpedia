-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.HO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:47.179386+00:00
-- url     : https://prove2.me/submissions/e936644d-d7f7-44e3-aadf-5bcfaf50f74d

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_eb.hex_bb.Thm_Formalism_MainNotions_LevelRaisingOperators_wirtBar_hol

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
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
  {f : (Fin (r + 1) → ℂ) → ℂ}
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (hf : DifferentiableOn ℂ f S.U) : S.HO f := by
  have hd : ∀ x ∈ S.U, DifferentiableAt ℂ f x :=
    fun x hx => (hf x hx).differentiableAt (S.isOpen.mem_nhds hx)
  exact ⟨fun x hx => (hd x hx).restrictScalars ℝ, fun k x hx => wirtBar_hol (hd x hx) k⟩
end Formalism.MainNotions.LevelRaisingOperators.Setup
