-- Prove2me | solution 1 for GlobalTheory.AdicConverge.hasSum_of_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:51:56.325689+00:00
-- url     : https://prove2.me/submissions/e0ebe6fc-4c21-4cbe-92b5-839edad0ac4b

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_e3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeries
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.RayEv.Transport
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdicConverge
open MvPolynomial Formalism.L2.Pj
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] {R : Type} [CommRing R] (f : R →+* C)
variable {W : Type} [CommRing W] [Algebra R W]
namespace GlobalTheory.AdicConverge
theorem _root_.solution (Λ : W →+ C) (J : Ideal W)
    (hbound : ∀ ε > 0, ∃ e : ℕ, ∀ x ∈ J ^ (e + 1), ‖Λ x‖ < ε) {X : Type} (s : W) (t : X → W)
    (hst : ∀ e : ℕ, ∃ S : Finset X, (∀ α ∉ S, t α ∈ J ^ (e + 1)) ∧ s - ∑ α ∈ S, t α ∈ J ^ (e + 1)) :
    HasSum (fun α => Λ (t α)) (Λ s) := by
  classical
  change Filter.Tendsto (fun S : Finset X => ∑ b ∈ S, Λ (t b)) Filter.atTop (nhds (Λ s))
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨e, he⟩ := hbound ε hε
  obtain ⟨S, hS1, hS2⟩ := hst e
  refine ⟨S, fun S' hS' => ?_⟩
  have hmem : s - ∑ α ∈ S', t α ∈ J ^ (e + 1) := by
    have h : s - ∑ α ∈ S', t α = (s - ∑ α ∈ S, t α) - ∑ α ∈ S' \ S, t α := by
      rw [← Finset.sum_sdiff hS']; abel
    rw [h]
    exact sub_mem hS2 (sum_mem fun α hα => hS1 α (Finset.mem_sdiff.1 hα).2)
  rw [dist_eq_norm, ← map_sum, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
  exact he _ hmem
end GlobalTheory.AdicConverge
