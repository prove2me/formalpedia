-- Prove2me | solution 1 for Tw.RatDarboux.matBC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:46.621565+00:00
-- url     : https://prove2.me/submissions/4fd45e19-7367-4018-b26c-d6b08453716d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_95.hex_bb.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsRationalDarbouxHermitianTensorAdeles
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Tw Tw.RatDarboux
open _root_.GlobalTheory
open scoped TensorProduct
open Matrix Module GlobalTheory.WeilM
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
variable (R : Type) [CommRing R] [Algebra F R]
namespace Tw.RatDarboux
theorem _root_.solution (x : Matrix α β E) :
    matBC R ((1 : R) ⊗ₜ[F] x) = x.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := F) R) := by
  ext i j
  rfl
end Tw.RatDarboux
