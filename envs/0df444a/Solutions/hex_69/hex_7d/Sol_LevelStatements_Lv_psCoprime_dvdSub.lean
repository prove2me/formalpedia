-- Prove2me | solution 1 for LevelStatements.Lv.psCoprime_dvdSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:32.772884+00:00
-- url     : https://prove2.me/submissions/dba130c0-474e-4482-95f9-1d1f4d4aee05

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Theorems.hex_c4.hex_d4.Thm_P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (a : PowerSeries O) :
    (X * (X + C (l : O)) : PowerSeries O) ∣ φ a - C (constantCoeff a) := by
  obtain ⟨b, hb⟩ : (X : PowerSeries O) ∣ a - C (constantCoeff a) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  have e : φ (a - C (constantCoeff a)) = φ a - C (constantCoeff a) := by
    rw [map_sub, powerSeries_algHom_C']
  rw [← e, hb, map_mul]
  exact dvd_mul_of_dvd_left h _
end LevelStatements.Lv
