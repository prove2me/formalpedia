-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.ug_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:11.205514+00:00
-- url     : https://prove2.me/submissions/7297ab83-7eea-4d06-9f88-27ff30b43c1d

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
variable [Invertible (2 : R)]
omit [Invertible (2 : R)]
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {ξ ξ' : E} {J J' : Matrix α α E} (h : ξ • J = ξ' • J') (hξ : IsUnit ξ') :
    GlobalTheory.WeilM.UG c J ≤ GlobalTheory.WeilM.UG c J' := by
  intro g hg
  have hg' : (g : Matrix α α E)ᵀ * J * (g : Matrix α α E).map c = J := hg
  show (g : Matrix α α E)ᵀ * J' * (g : Matrix α α E).map c = J'
  refine hξ.smul_left_cancel.1 ?_
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h, Matrix.mul_smul, Matrix.smul_mul, hg']
end PositivityTheory.ThKW.Sw
