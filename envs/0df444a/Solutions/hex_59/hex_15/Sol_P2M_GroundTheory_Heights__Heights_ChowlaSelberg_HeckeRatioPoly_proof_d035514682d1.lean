-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_proof_d035514682d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:01.631631+00:00
-- url     : https://prove2.me/submissions/94ebebfe-c64f-4f6b-9c62-0b2586542c13

import Mathlib
import Definitions.hex_81.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoly
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_65.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesRing
import Definitions.hex_06.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesInv
import Definitions.hex_f9.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PDeltaIntSeries
import Definitions.hex_22.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesNorm
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
import Definitions.hex_9c.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoly
import Theorems.hex_7f.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_exists_poly_94593ee05b04
import Theorems.hex_ed.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_natDegree_le_e37460e2b2a7
import Theorems.hex_53.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_limit_eq_zero_28f314219d8a
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_1c.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
open HeckeRatioPoly
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace HeckeRatioPoly
theorem _root_.solution (hA : JPolyLeading.Statement) (hB : HeckeRatioPoleOrders.Statement) :
    HeckeRatioPoly.Statement := by
  intro p hp hodd
  choose Q hQ using exists_poly p hp
  obtain ⟨h1, h2, h3⟩ := hB p hp hodd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨r, rfl⟩
    omega
  have ht : ∀ k {L : ℂ}, Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ (p - 1) *
      (heckeRatios ⟨p, hp.pos⟩ τ).esymm k) atImInfty (𝓝 L) →
      Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ (p - 1) * aeval (modularJ τ) (Q k))
        atImInfty (𝓝 L) := fun k _ h ↦ h.congr fun τ ↦ by rw [hQ]
  refine ⟨Q, hQ, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hle, heq⟩ := natDegree_le hA (ht k (h1 k hk))
    refine lt_of_le_of_ne hle fun hd ↦ ?_
    have hQ0 : Q k = 0 := leadingCoeff_eq_zero.1 (by exact_mod_cast heq hd)
    rw [hQ0, natDegree_zero] at hd
    omega
  · have htp := ht p h2
    obtain ⟨hle, heq⟩ := natDegree_le hA htp
    have hd : (Q p).natDegree = p - 1 :=
      le_antisymm hle (not_lt.1 fun hlt ↦ one_ne_zero (limit_eq_zero hA htp hlt))
    have hl : (Q p).leadingCoeff = 1 := by exact_mod_cast heq hd
    refine ⟨hl, hd, ?_⟩
    have ht3 : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ 0 *
        aeval (modularJ τ) (Q (p + 1))) atImInfty (𝓝 ((p : ℂ) ^ 12)) :=
      h3.congr fun τ ↦ by rw [hQ, pow_zero, one_mul]
    obtain ⟨hle3, heq3⟩ := natDegree_le hA ht3
    have hd3 : (Q (p + 1)).natDegree = 0 := by omega
    have hc := heq3 hd3
    rw [leadingCoeff, hd3] at hc
    rw [eq_C_of_natDegree_eq_zero hd3]
    congr 1
    exact_mod_cast hc
end HeckeRatioPoly
end GroundTheory.Heights₂.Heights.ChowlaSelberg
