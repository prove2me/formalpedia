-- Prove2me | solution 2 for PositivityTheory.ThKW.Sw.swapHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:40:05.783627+00:00
-- url     : https://prove2.me/submissions/56ac8a57-2953-4f0a-8774-d59f8cfd3d58

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
theorem solution {G M : Type} [Group G] [Monoid M] {H K : Subgroup (GL α E)} (hle : H ≤ K) (om : G × K →* M)
    (a : H) (g : G) : swapHom hle om (a, g) = om (g, Subgroup.inclusion hle a) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
