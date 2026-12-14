-- Prove2me | solution 1 for GlobalTheory.LatSumCmp.prod_cpow_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:07:50.440016+00:00
-- url     : https://prove2.me/submissions/43b79ca9-91ab-4548-ac53-8a6b0bc8c125

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
theorem solution {J : Type} (s : Finset J) (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℂ) :
    ∏ i ∈ s, ((f i : ℝ) : ℂ) ^ r = (((∏ i ∈ s, f i : ℝ)) : ℂ) ^ r := by
  classical
  refine _root_.Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [_root_.Finset.prod_insert ha, _root_.Finset.prod_insert ha, ih, _root_.Complex.ofReal_mul,
      _root_.Complex.mul_cpow_ofReal_nonneg (hf a) (_root_.Finset.prod_nonneg fun i _ => hf i)]
