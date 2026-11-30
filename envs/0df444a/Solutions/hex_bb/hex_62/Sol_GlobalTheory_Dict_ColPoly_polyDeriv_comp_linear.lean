-- Prove2me | solution 1 for GlobalTheory.Dict.ColPoly.polyDeriv_comp_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:14.799083+00:00
-- url     : https://prove2.me/submissions/154743c8-3ba6-49fe-b86d-c53bbe038cd0

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_5f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRowHighestHarmonicPolyDerivUnitaryAction
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColPoly
variable {σ κ W W' : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W']
namespace GlobalTheory.Dict.ColPoly
theorem _root_.solution {F : W' → ℂ} (hF : ContDiff ℂ (⊤ : ℕ∞) F) (A : W →L[ℂ] W')
    (P : MvPolynomial σ ℂ) (u : σ → W) (x : W) :
    I2.polyDeriv P u (fun z => F (A z)) x = I2.polyDeriv P (fun l => A (u l)) F (A x) := by
  unfold I2.polyDeriv
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hcomp := A.iteratedFDeriv_comp_right hF x
    (i := Multiset.card (Finsupp.toMultiset m)) (by exact_mod_cast le_top)
  rw [show (fun z => F (A z)) = F ∘ A from rfl, hcomp]
  rfl
end GlobalTheory.Dict.ColPoly
