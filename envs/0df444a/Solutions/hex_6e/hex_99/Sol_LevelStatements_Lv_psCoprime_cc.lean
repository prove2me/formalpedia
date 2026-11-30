-- Prove2me | solution 1 for LevelStatements.Lv.psCoprime_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:03.938629+00:00
-- url     : https://prove2.me/submissions/92a41dd1-8e2b-48b1-b24b-726f5adab6f8

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Theorems.hex_69.hex_7d.Thm_LevelStatements_Lv_psCoprime_dvdSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace LevelStatements.Lv
open PowerSeries IsLocalRing
private theorem constantCoeff_algHom_eq_of_X_mul_dvd {O : Type} [CommRing O] (l : ℕ)
    (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (a : PowerSeries O) :
    constantCoeff (φ a) = constantCoeff a := by
  have h1 := psCoprime_dvdSub l φ h a
  have h2 : (X : PowerSeries O) ∣ φ a - C (constantCoeff a) :=
    dvd_trans (dvd_mul_right (X : PowerSeries O) _) h1
  rw [PowerSeries.X_dvd_iff] at h2
  first
  | simpa [sub_eq_zero] using h2
  | (rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h2; exact h2)
end LevelStatements.Lv
end
end

set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (s : ℕ) :
    constantCoeff ((⇑φ)^[s] (X + C (l : O))) = (l : O) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', constantCoeff_algHom_eq_of_X_mul_dvd l φ h, ih]
end LevelStatements.Lv
