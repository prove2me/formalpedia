-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.twKQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:01.208333+00:00
-- url     : https://prove2.me/submissions/2a05d7b2-4d2d-4475-9d85-8692dac844d4

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_CompanionTheory_HtKernel_twK_gam_mul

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
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure]
    (θ : Twist μ) (f : CC K n) (x : G1 K n) : twKQ θ f (mk (Gam K n) x) = twK θ f x := by
  have h : mk (Gam K n) (Quotient.out (mk (Gam K n) x)) = mk (Gam K n) x := Quotient.out_eq _
  obtain ⟨γ, hγ⟩ := mk_eq_mk_iff.1 h
  change twK θ f (Quotient.out (mk (Gam K n) x)) = _
  rw [← hγ]
  exact twK_gam_mul K n μ θ f γ x γ.2
end GlobalTheory.CompanionTheory.HtKernel
