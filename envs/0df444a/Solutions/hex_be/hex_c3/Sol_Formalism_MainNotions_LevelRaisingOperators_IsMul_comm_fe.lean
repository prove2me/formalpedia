-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.IsMul.comm_fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:45.105118+00:00
-- url     : https://prove2.me/submissions/904180fe-f3b6-4e71-882c-489b1d3d0e83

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
namespace Formalism.MainNotions.LevelRaisingOperators
namespace IsMul
theorem _root_.solution {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (Fin m → ℂ)}
    {a : Module.End ℂ (SmU U E)} {f : (Fin m → ℂ) → ℂ} (ha : IsMul a f) {e : (Fin m → ℂ) → E →L[ℂ] E}
    (he : ContDiffOn ℝ ∞ e U) : a * fe U e = fe U e * a :=
  end_ext fun μ x hx => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ha _ x hx, fe_apply he _ hx, fe_apply he _ hx, ha _ x hx,
      map_smul]
end IsMul
end Formalism.MainNotions.LevelRaisingOperators
