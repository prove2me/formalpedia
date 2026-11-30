-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.LogD.cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:22:57.054916+00:00
-- url     : https://prove2.me/submissions/6fe6fd02-1ff1-4d4b-91d9-a8799640dc9b

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_5b.hex_f3.Thm_Formalism_MainNotions_LevelRaisingOperators_Wc_comp_hol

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
variable {m : ℕ}
namespace Formalism.MainNotions.LevelRaisingOperators
namespace LogD
theorem _root_.solution {u w : Fin m → ℂ} {s : ℂ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ} {κ : ℂ}
    (hf : LogD u w s f x κ) (hx : f x ∈ Complex.slitPlane) (t : ℂ) :
    Wc u w s (fderiv ℝ (fun y => f y ^ t) x) = t * κ * f x ^ t := by
  have h0 : f x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hd : HasDerivAt (fun z : ℂ => z ^ t) (t * f x ^ (t - 1) * 1) (f x) := (hasDerivAt_id (f x)).cpow_const hx
  rw [Wc_comp_hol hd hf.1, hf.2, Complex.cpow_sub _ _ h0, Complex.cpow_one]
  field_simp
end LogD
end Formalism.MainNotions.LevelRaisingOperators
