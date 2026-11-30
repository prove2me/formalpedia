-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.small_residual_small_deviation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:34.284659+00:00
-- url     : https://prove2.me/submissions/16db7aa8-b9a2-43ad-bb1f-426246baf96e

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Theorems.hex_ab.hex_1d.Thm_SoberonConvexBody_BallCompactness_continuous_deviation
import Theorems.hex_d3.hex_05.Thm_SoberonConvexBody_BallCompactness_deviation_eq_zero
import Theorems.hex_54.hex_16.Thm_SoberonConvexBody_BallCompactness_lowResidual_nonneg
import Theorems.hex_65.hex_63.Thm_SoberonConvexBody_BallCompactness_component_le_lowResidual
import Theorems.hex_1e.hex_98.Thm_SoberonConvexBody_BallCompactness_isCompact_configs
import Theorems.hex_e2.hex_88.Thm_SoberonConvexBody_BallCompactness_mem_compactConfigs
import Theorems.hex_b2.hex_96.Thm_SoberonConvexBody_BallCompactness_continuousOn_lowResidual
import Theorems.hex_aa.hex_b2.Thm_SoberonConvexBody_BallReflection_low_zero_rigidity


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (zeta : Real) (hzeta : 0 < zeta) :
    ∃ r0 : Real, 0 < r0 ∧ forall p : Param,
      p ∈ compactConfigs -> lowResidual p < r0 -> deviation p < zeta := by
  let T : Set Param := compactConfigs ∩ {p | zeta ≤ deviation p}
  have hT : IsCompact T := isCompact_configs.inter_right
    (isClosed_le continuous_const continuous_deviation)
  have hpos : ∀ p ∈ T, 0 < lowResidual p := by
    intro p hp
    by_contra! hle
    have heq : lowResidual p=0 := le_antisymm hle (lowResidual_nonneg p)
    have hz : forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 -> walsh ballMeasure (cfg p) I=0 := by
      intro I hI hcard
      have h := component_le_lowResidual p I hI hcard
      rw [heq] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    obtain ⟨hoff,hn⟩ := low_zero_rigidity (cfg p) (((mem_compactConfigs p).mp hp.1).1) hz
    have hd := deviation_eq_zero p hoff hn
    have hh := hp.2
    change zeta ≤ deviation p at hh
    linarith
  obtain ⟨r0,hr0,hmin⟩ := hT.exists_forall_le'
    (continuousOn_lowResidual.mono Set.inter_subset_left) hpos
  refine ⟨r0,hr0,?_⟩
  intro p hp hr
  by_contra! hn
  have h := hmin p ⟨hp,hn⟩
  linarith
end SoberonConvexBody.BallCompactness
