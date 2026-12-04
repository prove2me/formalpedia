-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.dist_le_of_distOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:33.246095+00:00
-- url     : https://prove2.me/submissions/053cafe8-b177-4463-aa0a-0be07b7a4b1c

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Theorems.hex_2f.hex_c8.Thm_GlobalTheory_LowTypeRestriction_distOne_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec
namespace GlobalTheory.LowTypeRestriction
theorem _root_.solution {n : ℕ} {x : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : distOne x ≤ δ ^ 2) :
    (x : Fin n → Fin n → ℂ) ∈ Metric.closedBall (α := Fin n → Fin n → ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) δ := by
  refine (Metric.mem_closedBall (α := Fin n → Fin n → ℂ)).2 ((dist_pi_le_iff hδ).2 fun i => (dist_pi_le_iff hδ).2 fun j => ?_)
  rw [dist_eq_norm]
  have h1 : ‖(x - 1) i j‖ ^ 2 ≤ δ ^ 2 := by
    refine le_trans ?_ h
    rw [distOne_eq]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i, ‖(x - 1) i j‖ ^ 2)
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun i => ‖(x - 1) i j‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq' h1 hδ |>.2
end GlobalTheory.LowTypeRestriction
