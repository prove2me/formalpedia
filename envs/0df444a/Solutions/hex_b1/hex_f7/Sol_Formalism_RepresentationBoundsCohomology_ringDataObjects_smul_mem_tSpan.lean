-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.smul_mem_tSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:51.297582+00:00
-- url     : https://prove2.me/submissions/fed6c383-2fc3-46ce-9c00-2b59e1d955cf

import Definitions.hex_5b.hex_a0.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CharpolyRevMap
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Definitions.hex_03.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingDataObjects

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {X : Type} (T : Subalgebra O (X → O))
  {d : Type} [Fintype d] [DecidableEq d] {G : Type} [Monoid G] (r : G →* (X → Matrix d d K))
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {f : X → O} (hf : f ∈ T) {F : X → Matrix d d K} (h : F ∈ tSpan T r) :
    (fun x => algebraMap O K (f x) • F x) ∈ tSpan T r := by
  obtain ⟨s, c, hc, rfl⟩ := (mem_tSpan_iff T r _).1 h
  refine (mem_tSpan_iff T r _).2 ⟨s, fun g => f * c g, fun g => T.mul_mem hf (hc g), ?_⟩
  funext x
  simp [term, Finset.sum_apply, Finset.smul_sum, smul_smul, map_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← map_mul, algebraMap_smul]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
