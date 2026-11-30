-- Prove2me | solution 1 for GlobalTheory.Core.Rk.rank_toMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:40:09.326172+00:00
-- url     : https://prove2.me/submissions/20ebbc87-cb4c-40b1-94ba-701425379a67

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
namespace GlobalTheory.Core.Rk
theorem _root_.solution {K V W ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K W) (φ : V →ₗ[K] W) :
    (LinearMap.toMatrix b c φ).rank = finrank K (LinearMap.range φ) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ c b, Matrix.toLin_toMatrix]
end GlobalTheory.Core.Rk
