-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.chi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:29.443354+00:00
-- url     : https://prove2.me/submissions/1d777b9f-8fd5-4c08-856e-953f87fbd9c5

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_add
import Theorems.hex_d2.hex_36.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_mul
import Theorems.hex_36.hex_58.Thm_GlobalTheory_CompanionTheory_RgEisFin_unit_mem
import Theorems.hex_24.hex_67.Thm_GlobalTheory_CompanionTheory_RgEisFin_val_mul
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_eq
import Theorems.hex_72.hex_d8.Thm_GlobalTheory_CompanionTheory_RgEisFin_exists_of_chi_ne_zero
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_CompanionTheory_RgEisFin_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M) (hM : M ≠ 0) (hU : LiftUnit)
    {a b : FiniteAdeleRing (𝓞 k) k} (ha : a ∈ OH k) (hb : b ∈ OH k) :
    chi ω M (a * b) = chi ω M a * chi ω M b := by
  by_cases h1 : chi ω M a = 0
  · rw [h1, zero_mul]
    by_contra hn
    exact lift hL hM hU ha hb hn h1
  by_cases h2 : chi ω M b = 0
  · rw [h2, mul_zero]
    by_contra hn
    rw [mul_comm] at hn
    exact lift hL hM hU hb ha hn h2
  obtain ⟨u, hu, hu'⟩ := exists_of_chi_ne_zero h1
  obtain ⟨w, hw, hw'⟩ := exists_of_chi_ne_zero h2
  rw [chi_eq hL hu hu', chi_eq hL hw hw', ← val_mul]
  refine chi_eq hL (mul_mem hu hw) ?_
  have e : a * b - ((u * w : (FiniteAdeleRing (𝓞 k) k)ˣ) : FiniteAdeleRing (𝓞 k) k) =
      a * (b - (w : FiniteAdeleRing (𝓞 k) k)) +
        (w : FiniteAdeleRing (𝓞 k) k) * (a - (u : FiniteAdeleRing (𝓞 k) k)) := by
    rw [Units.val_mul]; ring
  rw [e]
  exact inM_add (inM_mul ha hw') (inM_mul (unit_mem hw) hu')
end GlobalTheory.CompanionTheory.RgEisFin
