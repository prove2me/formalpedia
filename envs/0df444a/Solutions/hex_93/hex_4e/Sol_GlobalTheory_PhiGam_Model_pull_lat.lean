-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.pull_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:07.709641+00:00
-- url     : https://prove2.me/submissions/03eadf9c-35d3-4202-a3d6-0034f8efdeba

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_77.hex_fa.Thm_GlobalTheory_PhiGam_Model_mem_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution (p : ℕ) [Fact p.Prime] (a : ℤ) :
    pull (lin (ringModel p).φ) (lat (ZMod p) a) = lat (ZMod p) (p * a) := by
  have hφ : ∀ y : (ZMod p)⸨X⸩, lin (ringModel p).φ y = y ^ p := fun y => by
    change FiniteField.frobeniusAlgHom (ZMod p) _ y = y ^ p
    rw [FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hpow : (vv (ZMod p) ^ a) ^ p = vv (ZMod p) ^ ((p : ℤ) * a) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  apply le_antisymm
  · unfold pull
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, rfl⟩ := mem_lat.mp hy
    rw [SetLike.mem_coe, hφ, mul_pow, hpow, ← map_pow]
    exact mem_lat.mpr ⟨b ^ p, rfl⟩
  · unfold lat pull
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨vv (ZMod p) ^ a, Submodule.mem_span_singleton_self _, ?_⟩
    rw [hφ, hpow]
end GlobalTheory.PhiGam.Model
