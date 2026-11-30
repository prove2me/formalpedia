-- Prove2me | solution 1 for GlobalTheory.ValCount.exists_vord_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:23.00558+00:00
-- url     : https://prove2.me/submissions/996ba1d1-9d05-4f6d-9b19-6d3832b474a2

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_ValCount_vord_mul
import Theorems.hex_37.hex_a0.Thm_GlobalTheory_ValCount_vord_zpow
import Theorems.hex_94.hex_26.Thm_GlobalTheory_ValCount_vord_of_isUnit
import Theorems.hex_60.hex_c7.Thm_GlobalTheory_ValCount_vord_irreducible
import Theorems.hex_19.hex_e4.Thm_GlobalTheory_ValCount_vord_pos
import Theorems.hex_73.hex_dd.Thm_GlobalTheory_ValCount_exists_eq_unit_mul_zpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (φ : K →+* L) (V : ValuationSubring L) [IsDiscreteValuationRing V]
    [IsDiscreteValuationRing (V.comap φ)] :
    ∃ e : ℤ, 0 < e ∧ ∀ a : K, a ≠ 0 → vord V (φ a) = e * vord (V.comap φ) a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (V.comap φ)
  have h2 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h2' : φ ϖ ≠ 0 := (map_ne_zero φ).2 h2
  have h4 : (ϖ : K) ∈ (V.comap φ).nonunits := (ValuationSubring.coe_mem_nonunits_iff (a := ϖ)).2 hϖ.not_isUnit
  refine ⟨vord V (φ ϖ), vord_pos V h2' ((mem_nonunits_comap φ V _).1 h4), fun a ha => ?_⟩
  obtain ⟨n, u, hu, hu'⟩ := exists_eq_unit_mul_zpow (V.comap φ) hϖ ha
  have h1 : (u : K) ≠ 0 := fun h => hu.ne_zero (Subtype.ext h)
  have h3 : vord V (φ u) = 0 := by
    have := vord_of_isUnit V (a := vres φ V u) (hu.map (vres φ V))
    rwa [coe_vres] at this
  have h5 : vord V (φ a) = n * vord V (φ ϖ) := by
    rw [hu', map_mul, map_zpow₀, vord_mul V ((map_ne_zero φ).2 h1) (zpow_ne_zero _ h2'), h3, vord_zpow, zero_add]
  have h6 : vord (V.comap φ) a = n := by
    rw [hu', vord_mul _ h1 (zpow_ne_zero _ h2), vord_of_isUnit _ hu, vord_zpow, vord_irreducible _ hϖ]
    ring
  rw [h5, h6, mul_comm]
end GlobalTheory.ValCount
