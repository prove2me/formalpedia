-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Proportionality_UniformIntegrabilityCore_proof_04987a05bea3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:43.786752+00:00
-- url     : https://prove2.me/submissions/e134bc56-3223-4eb0-a4a6-1a645c0b27eb

import Mathlib
import Definitions.hex_3f.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_Statements
import Definitions.hex_e3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_PUniformIntegrabilityCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.Proportionality
open Filter Topology
namespace GroundTheory.Heights₂.Heights.Proportionality
namespace UniformIntegrabilityCore
theorem _root_.solution : UniformIntegrabilityCore.Statement := by
  intro J j₀ Cst E ⟨hbase, hj, hC, hE, hrec⟩ a
  induction a with
  | zero =>
    intro η hη
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.1 ((tendsto_order.1 hj).2 η hη)
    refine ⟨u, 1, hu, one_pos, ?_⟩
    intro ε t hε hεu ht _
    have hjε : j₀ ε < η := hsub ⟨hε, hεu⟩
    linarith [hbase ε t hε ht]
  | succ a ih =>
    intro η hη
    obtain ⟨t₀, hEt₀, ht₀⟩ :=
      (((tendsto_order.1 hE).2 (η / 2) (half_pos hη)).and self_mem_nhdsWithin).exists
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    have hcpos : 0 < 1 + Cst t₀ := by linarith [hC t₀]
    obtain ⟨ε₀, t₁, hε₀, ht₁, hJ⟩ := ih (η / (2 * (1 + Cst t₀))) (by positivity)
    refine ⟨ε₀, min t₁ t₀, hε₀, lt_min ht₁ ht₀', ?_⟩
    intro ε t hε hεle ht htle
    have h1 := hrec a ε t₀ t hε ht (htle.trans (min_le_right _ _))
    have h2 := hJ ε t hε hεle ht (htle.trans (min_le_left _ _))
    have h3 : (1 + Cst t₀) * J a ε t ≤ (1 + Cst t₀) * (η / (2 * (1 + Cst t₀))) :=
      mul_le_mul_of_nonneg_left h2 hcpos.le
    have h4 : (1 + Cst t₀) * (η / (2 * (1 + Cst t₀))) = η / 2 := by
      field_simp
    linarith
end UniformIntegrabilityCore
end GroundTheory.Heights₂.Heights.Proportionality
