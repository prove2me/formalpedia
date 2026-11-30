-- Prove2me | solution 1 for GlobalTheory.UnitDet.exists_aniso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:44:43.939406+00:00
-- url     : https://prove2.me/submissions/1de6d1ba-1507-4def-a0b9-715645ca53a6

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminant
import Theorems.hex_3e.hex_36.Thm_GlobalTheory_UnitDet_exists_imag
import Theorems.hex_1b.hex_de.Thm_GlobalTheory_UnitDet_herm_single
import Theorems.hex_47.hex_07.Thm_GlobalTheory_FlagData_herm_add_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitDet
namespace GlobalTheory.UnitDet
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {G : Matrix (Fin r) (Fin r) E} (hdet : G.det ≠ 0) (hr : 0 < r) :
    ∃ e : Fin r → E, ReciprocityTheory.ChartRestriction.G.FD.herm G e e ≠ 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨ξ, hξ0, hξ⟩ := exists_imag E
  have h0 : ∀ x y, ReciprocityTheory.ChartRestriction.G.FD.herm G x y = 0 := by
    intro x y
    have h1 := hne (x + (1:E) • y)
    have h2 := hne (x + ξ • y)
    rw [GlobalTheory.FlagData.herm_add_smul_left, GlobalTheory.FlagData.herm_add_smul_right,
      GlobalTheory.FlagData.herm_add_smul_right, hne x, hne y] at h1 h2
    simp only [ReciprocityTheory.ChartRestriction.G.FD.cc, map_one, hξ] at h1 h2
    have h3 : (-2 * ξ) * ReciprocityTheory.ChartRestriction.G.FD.herm G x y = 0 := by linear_combination h2 - ξ * h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (by simpa using hξ0)
    · exact h
  apply hdet
  have hG0 : G = 0 := by
    ext a b
    rw [← herm_single G a b, h0]
    rfl
  rw [hG0]
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  simp
end GlobalTheory.UnitDet
