-- Prove2me | solution 1 for GroundTheory.Global.exists_norm_schwartz_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:12.359134+00:00
-- url     : https://prove2.me/submissions/fd34cd5c-5d45-4199-812b-4ac75b224c82

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Theorems.hex_67.hex_97.Thm_GroundTheory_Global_norm_le_norm_homeomorphMixedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (φ : 𝓢(mixedSpace K, ℂ)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : InfiniteAdeleRing K,
      ‖φ (homeomorphMixedSpace K x)‖ ≤ C * ∏ w, ((1 + ‖x w‖) ^ k)⁻¹ := by
  set d := Fintype.card (InfinitePlace K)
  set C := 2 ^ (k * d) *
    (Finset.Iic (k * d, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  set y := homeomorphMixedSpace K x
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k * d, 0)) le_rfl le_rfl φ y
  rw [norm_iteratedFDeriv_zero] at h1
  have hprod : ∏ w, (1 + ‖x w‖) ^ k ≤ (1 + ‖y‖) ^ (k * d) := by
    calc ∏ w, (1 + ‖x w‖) ^ k ≤ ∏ _w : InfinitePlace K, (1 + ‖y‖) ^ k :=
          Finset.prod_le_prod (fun w _ ↦ by positivity) fun w _ ↦
            pow_le_pow_left₀ (by positivity) (by linarith [norm_le_norm_homeomorphMixedSpace x w]) k
      _ = (1 + ‖y‖) ^ (k * d) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hpos : 0 < ∏ w, (1 + ‖x w‖) ^ k := Finset.prod_pos fun w _ ↦ by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖φ y‖ * ∏ w, (1 + ‖x w‖) ^ k ≤ ‖φ y‖ * (1 + ‖y‖) ^ (k * d) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = (1 + ‖y‖) ^ (k * d) * ‖φ y‖ := mul_comm _ _
    _ ≤ C := h1
end GroundTheory.Global
