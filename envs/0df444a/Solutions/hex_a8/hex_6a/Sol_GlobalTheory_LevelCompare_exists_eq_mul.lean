-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:39:48.801187+00:00
-- url     : https://prove2.me/submissions/53cc441b-8eeb-4ce1-b39c-f5223cfeeace

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_de.hex_c2.Thm_GlobalTheory_LevelCompare_zhat_ext
import Theorems.hex_03.hex_55.Thm_GlobalTheory_LevelCompare_red_compat
import Theorems.hex_75.hex_f8.Thm_GlobalTheory_LevelCompare_exists_zhat
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
namespace GlobalTheory.LevelCompare
theorem _root_.solution {n : ℕ+} {z : Zhat} (h : Zhat.red n z = 0) : ∃ w : Zhat, z = (n : ℕ) * w := by
  have key : ∀ m : ℕ+, ∃ c : ℤ, Zhat.red (n * m) z = ((n : ℕ) * c : ℤ) := fun m => by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Zhat.red (n * m) z)
    have h1 := red_compat z n (n * m) (by simp)
    rw [← hk, map_intCast, h, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨c, rfl⟩ := h1
    exact ⟨c, hk.symm⟩
  choose c hc using key
  obtain ⟨w, hw⟩ := exists_zhat c fun m m' h => by
    have h1 := red_compat z (n * m) (n * m') (by simpa using Nat.mul_dvd_mul_left n h)
    rw [hc, hc, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub] at h1
    push_cast at h1
    have := (mul_dvd_mul_iff_left (a := ((n : ℕ) : ℤ)) (by simp)).1 h1
    rwa [dvd_sub_comm] at this
  refine ⟨w, zhat_ext fun m => ?_⟩
  rw [← red_compat z m (n * m) (by simp), hc, map_intCast, map_mul, hw, map_natCast]
  push_cast
  rfl
end GlobalTheory.LevelCompare
