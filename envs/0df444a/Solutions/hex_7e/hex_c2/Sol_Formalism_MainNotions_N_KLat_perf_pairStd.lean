-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.perf_pairStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:37:00.460195+00:00
-- url     : https://prove2.me/submissions/14c4bcbd-07ff-40dc-97a4-113f46607405

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution : PerfectRight (pairStd (O := O) (n := n)) := by
  intro ψ
  refine ⟨fun a => ψ (fun j => if a = j then 1 else 0), fun x => ?_, fun f hf => ?_⟩
  · rw [pairStd_apply, LinearMap.pi_apply_eq_sum_univ ψ x]
    simp [dotProduct, smul_eq_mul]
  · funext a
    have h := hf (fun j => if a = j then 1 else 0)
    rw [pairStd_apply] at h
    simpa [dotProduct] using h
end Formalism.MainNotions.N.KLat
