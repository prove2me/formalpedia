-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.slice_decay
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:43:54.582639+00:00
-- url     : https://prove2.me/submissions/b6d5d33a-ef33-41fa-8b39-1e5f19a16702

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_98.hex_99.Thm_GlobalTheory_SchwartzBox_norm_le_max_comp
import Theorems.hex_16.hex_bf.Thm_GlobalTheory_ThK_Dbl_slice_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]
theorem solution (T : 𝓢(κ → V, ℂ) →L[ℂ] 𝓢(κ → V, ℂ)) (f : 𝓢(κ ⊕ κ → V, ℂ)) (N : ℕ) :
    ∃ C : ℝ, ∀ z : κ ⊕ κ → V, ‖z‖ ^ N * ‖T (slice (z ∘ Sum.inl) f) (z ∘ Sum.inr)‖ ≤ C := by
  obtain ⟨C, h⟩ := slice_bound T f N 0
  obtain ⟨C', h'⟩ := slice_bound T f 0 N
  refine ⟨max C C', fun z => ?_⟩
  rcases le_max_iff.1 (GlobalTheory.SchwartzBox.norm_le_max_comp z) with e | e
  · refine le_max_of_le_left (le_trans ?_ (h (z ∘ Sum.inl) (z ∘ Sum.inr)))
    rw [pow_zero, one_mul]; gcongr
  · refine le_max_of_le_right (le_trans ?_ (h' (z ∘ Sum.inl) (z ∘ Sum.inr)))
    rw [pow_zero, one_mul]; gcongr
