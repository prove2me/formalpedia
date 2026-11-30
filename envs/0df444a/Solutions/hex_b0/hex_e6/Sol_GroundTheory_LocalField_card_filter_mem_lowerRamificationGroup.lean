-- Prove2me | solution 1 for GroundTheory.LocalField.card_filter_mem_lowerRamificationGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:21.175867+00:00
-- url     : https://prove2.me/submissions/c3a47346-2ed1-4e49-9d5d-52eb8df2b741

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_0f.hex_e4.Thm_GroundTheory_LocalField_lowerIndex_ne_top
import Theorems.hex_44.hex_3b.Thm_GroundTheory_LocalField_mem_lowerRamificationGroup_natCast_iff_lowerIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
open Classical
namespace GroundTheory.LocalField
theorem _root_.solution {N : ℕ} (hN : lowerRamificationGroup K L N = ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    ((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)).card =
      (lowerIndex K L σ).toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lowerIndex_ne_top hσ)
  have hnN : n ≤ N := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have hmem : σ ∈ lowerRamificationGroup K L N := by
      rw [mem_lowerRamificationGroup_natCast_iff_lowerIndex, ← hn]
      exact_mod_cast hlt
    rw [hN, Subgroup.mem_bot] at hmem
    exact hσ hmem
  have hfilter : (Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i) =
      Finset.range n := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range,
      mem_lowerRamificationGroup_natCast_iff_lowerIndex, ← hn, Nat.cast_le]
    omega
  rw [hfilter, Finset.card_range, ← hn, ENat.toNat_natCast]
end GroundTheory.LocalField
