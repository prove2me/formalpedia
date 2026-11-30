-- Prove2me | solution 1 for GlobalTheory.SeenSize.le_vsize_mul_quotHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:12:02.180621+00:00
-- url     : https://prove2.me/submissions/53415c17-a565-4b01-9807-c7d06d436ed3

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_SeenSize_rat_size
import Theorems.hex_b4.hex_1b.Thm_GlobalTheory_SeenSize_vsize_rat_le
import Theorems.hex_39.hex_d5.Thm_GlobalTheory_SeenSize_exists_seen_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1a.hex_2e.Thm_GlobalTheory_Grow_exists_height_le_two_mul_quotHeight
import Theorems.hex_47.hex_40.Thm_GlobalTheory_HtOrth_vsize_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
namespace GlobalTheory.SeenSize
theorem _root_.solution : ∀ (D : D7) (V : HSp D), ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (g : GA D V)
    (ξ : Fin V.rank → D.host.E), ξ ≠ 0 → c ≤ GlobalTheory.HtOrth.vsize (GlobalTheory.HtOrth.seen V g ξ) * GlobalTheory.Grow.quotHeight V g ^ N := by
  intro D V
  set K : ℝ := ((V.rank : ℝ) + 1) ^ Fintype.card (InfinitePlace D.host.F) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(2 * K)⁻¹, 1, by positivity, fun g ξ hξ => ?_⟩
  obtain ⟨γ, hγ, hle⟩ := GlobalTheory.Grow.exists_height_le_two_mul_quotHeight V g
  obtain ⟨η, hη, he⟩ := exists_seen_mul hγ g hξ
  have h1 := (rat_size η hη).2.trans (vsize_rat_le V (γ * g) η hη)
  rw [he, ← hK] at h1
  have hs := vsize_nonneg (seen V g ξ)
  rw [pow_one, inv_le_iff_one_le_mul₀' (by positivity)]
  calc (1 : ℝ) ≤ K * GlobalTheory.Grow.height V (γ * g) * vsize (seen V g ξ) := h1
    _ ≤ K * (2 * GlobalTheory.Grow.quotHeight V g) * vsize (seen V g ξ) := by gcongr
    _ = _ := by ring
end GlobalTheory.SeenSize
