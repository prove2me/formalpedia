-- Prove2me | solution 1 for GlobalTheory.T.exists_lift_valuative_criterion_varieties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:46.474707+00:00
-- url     : https://prove2.me/submissions/a33ae730-96a1-4d70-9afc-d9977204ef22

import Mathlib
import Definitions.hex_6d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarieties
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarietiesStatement
import Theorems.hex_9b.hex_f5.Thm_GlobalTheory_FlagPush_exists_lift_of_var


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (X Y : Var F) (f : Y.X ⟶ X.X), f ≫ X.str = Y.str → ∀ (K : Type) [Field K] (V : ValuationSubring K) (v₁ : Sp V ⟶ Y.X) (q₂ : Sp K ⟶ Y.X), q₂ ≫ f = spMap (algebraMap V K) ≫ v₁ ≫ f → ∃ v₂ : Sp V ⟶ Y.X, spMap (algebraMap V K) ≫ v₂ = q₂ ∧ v₂ ≫ f = v₁ ≫ f := by
  first | exact @GlobalTheory.FlagPush.exists_lift_of_var | exact GlobalTheory.FlagPush.exists_lift_of_var | (intros; apply GlobalTheory.FlagPush.exists_lift_of_var <;> assumption)
end _root_.GlobalTheory.T
