-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.eventually_lt_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:48:36.564167+00:00
-- url     : https://prove2.me/submissions/d923e7f3-273c-41e5-ab7e-2efca8bf34d3

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (Y : ℝ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, Y < Ideal.absNorm v.asIdeal := by
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ ⌊Y⌋₊}.Finite := Ideal.finite_setOf_absNorm_le _
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal := fun a b h => HeightOneSpectrum.ext h
  refine Filter.eventually_cofinite.2 ((hfin.preimage hinj.injOn).subset fun v hv => ?_)
  have h1 : (Ideal.absNorm v.asIdeal : ℝ) ≤ Y := not_lt.1 hv
  have h2 : 0 ≤ Y := (Nat.cast_nonneg _).trans h1
  exact Nat.le_floor h1
end GlobalTheory.CompanionTheory.HtKernel
