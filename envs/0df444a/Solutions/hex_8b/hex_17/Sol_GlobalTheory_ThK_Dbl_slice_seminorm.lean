-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.slice_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:54.880166+00:00
-- url     : https://prove2.me/submissions/63e65c4e-32bd-4ff0-abb2-152c021fbe34

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_3d.hex_f0.Thm_GlobalTheory_SchwartzBox_norm_iteratedFDeriv_restr_le
import Theorems.hex_e1.hex_0e.Thm_GlobalTheory_SchwartzBox_restr_apply
import Theorems.hex_98.hex_f6.Thm_GlobalTheory_ThK_Dbl_slice_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]
private theorem portHelper8996bf978319 (x u : κ → V) : dgL V κ u + Sum.elim x 0 = Sum.elim (u + x) u := by
  funext i; cases i <;> simp [dgL, GlobalTheory.SchwartzBox.restr_apply]
end Real
end GlobalTheory.ThK.Dbl
end
end


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]
private theorem portHelperfdaccbae45a8 (x u : κ → V) : ‖x‖ ≤ ‖Sum.elim x u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (Sum.elim x u) (.inl i)
end Real
end GlobalTheory.ThK.Dbl
end
end


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]
private theorem portHelper70063bb22afe (x u : κ → V) : ‖u‖ ≤ ‖Sum.elim x u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (Sum.elim x u) (.inr i)
end Real
end GlobalTheory.ThK.Dbl
end
end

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

theorem solution (f : 𝓢(κ ⊕ κ → V, ℂ)) (N k n : ℕ) (x : κ → V) :
    ‖x‖ ^ N * SchwartzMap.seminorm ℂ k n (slice x f) ≤ 2 ^ N * SchwartzMap.seminorm ℂ (N + k) n f := by
  have key : ∀ u, ‖x‖ ^ N * (‖u‖ ^ k * ‖iteratedFDeriv ℝ n (slice x f) u‖) ≤
      2 ^ N * SchwartzMap.seminorm ℂ (N + k) n f := fun u => by
    have e : ⇑(slice x f) = fun y => (SchwartzMap.compSubConstCLM ℂ (-Sum.elim x 0) f) (y ∘ Sum.elim id id) := by
      funext y; rw [slice_apply, ← GlobalTheory.ThK.Dbl.portHelper8996bf978319]; simp [dgL, GlobalTheory.SchwartzBox.restr_apply]
    have h1 := GlobalTheory.SchwartzBox.norm_iteratedFDeriv_restr_le (Sum.elim id id)
      (SchwartzMap.compSubConstCLM ℂ (-Sum.elim x 0) f) n u
    have e2 : ⇑(SchwartzMap.compSubConstCLM ℂ (-Sum.elim x 0) f) = fun z => f (z + Sum.elim x 0) := by
      funext z; simp
    rw [← e, e2, iteratedFDeriv_comp_add_right, show u ∘ Sum.elim id id + Sum.elim x 0 = _ from GlobalTheory.ThK.Dbl.portHelper8996bf978319 x u] at h1
    set z := Sum.elim (u + x) u
    have hu : ‖u‖ ≤ ‖z‖ := GlobalTheory.ThK.Dbl.portHelper70063bb22afe _ _
    have hx : ‖x‖ ≤ 2 * ‖z‖ := by
      have := norm_sub_le (u + x) u
      have h : ‖u + x‖ ≤ ‖z‖ := GlobalTheory.ThK.Dbl.portHelperfdaccbae45a8 _ _
      rw [add_sub_cancel_left] at this; linarith
    calc _ ≤ (2 * ‖z‖) ^ N * (‖z‖ ^ k * ‖iteratedFDeriv ℝ n f z‖) := by gcongr
      _ = 2 ^ N * (‖z‖ ^ (N + k) * ‖iteratedFDeriv ℝ n f z‖) := by ring
      _ ≤ _ := by gcongr; exact SchwartzMap.le_seminorm ℂ _ _ f z
  rcases (pow_nonneg (norm_nonneg x) N).eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  · rw [mul_comm, ← le_div_iff₀ h]
    exact SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun u => by rw [le_div_iff₀ h, mul_comm]; exact key u
