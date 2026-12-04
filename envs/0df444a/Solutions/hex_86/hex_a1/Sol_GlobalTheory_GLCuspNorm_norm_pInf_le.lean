-- Prove2me | solution 1 for GlobalTheory.GLCuspNorm.norm_pInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:25:44.016512+00:00
-- url     : https://prove2.me/submissions/a7bb7179-a5ab-4d14-8bb5-d9e5448c8178

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_81.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLe
import Theorems.hex_fb.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_normAtPlace_ringEquiv_mixedSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GLCuspNorm
open scoped Classical
namespace GlobalTheory.GLCuspNorm
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (x : Ad E) :
    ‖pInf E x‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace E x.1‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
  have h1 : ‖pInf E x w‖ = ‖x.1 w‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).isometry.norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))) (x.1 w)
  rw [h1, ← GroundTheory.Automorphic.CuspidalSpectrum.normAtPlace_ringEquiv_mixedSpace, mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w _) (Finset.mem_univ w)
end GlobalTheory.GLCuspNorm
