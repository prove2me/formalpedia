-- Prove2me | solution 1 for GlobalTheory.T.ample_of_finite_surjective_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:20:30.310153+00:00
-- url     : https://prove2.me/submissions/33284b81-f988-4580-ba1b-8f7e2fee0af9

import Mathlib
import Definitions.hex_e6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfFiniteSurjectivePullback
import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_78.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfFiniteSurjectivePullbackStatement
import Theorems.hex_aa.hex_6b.Thm_GlobalTheory_FiniteAmple_isAmpleLB_of_pull
import Theorems.hex_d0.hex_a3.Thm_GlobalTheory_NormalDescent_isAmpleLB_of_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X X' : Scheme.{0}) (f : X' ⟶ X), AlgebraicGeometry.IsNoetherian X → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X →
    IsFinite f → Function.Surjective f → ∀ L : ReciprocityTheory.ChartRestriction.G.Semi.LB X, L.IsLB → GlobalTheory.IsAmpleLB (L.pull f) → GlobalTheory.IsAmpleLB L := by
  first | exact @GlobalTheory.NormalDescent.isAmpleLB_of_pull | exact GlobalTheory.NormalDescent.isAmpleLB_of_pull | (intros; apply GlobalTheory.NormalDescent.isAmpleLB_of_pull <;> assumption)
end _root_.GlobalTheory.T
