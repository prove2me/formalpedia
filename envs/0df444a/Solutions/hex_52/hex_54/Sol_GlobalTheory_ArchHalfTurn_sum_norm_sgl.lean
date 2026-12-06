-- Prove2me | solution 1 for GlobalTheory.ArchHalfTurn.sum_norm_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:04.032483+00:00
-- url     : https://prove2.me/submissions/29931f36-8f22-40a8-8f8e-f5fb886d54fd

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Theorems.hex_4a.hex_12.Thm_GlobalTheory_ArchHalfTurn_sgl_apply_self
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_ArchHalfTurn_sgl_apply_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn
namespace GlobalTheory.ArchHalfTurn
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) (c : v.Completion) :
    ∑ w, ‖sgl v c w‖ = ‖c‖ := by
  rw [Finset.sum_eq_single v, sgl_apply_self]
  · intro w _ hw; rw [sgl_apply_ne _ hw, norm_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end GlobalTheory.ArchHalfTurn
