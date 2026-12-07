-- Prove2me | solution 1 for GroundTheory.Global.artinL_eq_LFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:05.407399+00:00
-- url     : https://prove2.me/submissions/a8e4a530-6258-4dcf-a25d-7c4cf282d5fa

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Theorems.hex_ea.hex_cc.Thm_GroundTheory_Global_artinLocalLog_character
import Theorems.hex_61.hex_bb.Thm_GroundTheory_Global_HeckeCharacter_LFunction_hasProd_all
import Theorems.hex_67.hex_00.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_dvd
import Theorems.hex_9e.hex_f4.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_not_dvd
import Theorems.hex_2e.hex_a8.Thm_GroundTheory_Global_HeckeCharacter_idealCharacter_primeIdealUnit
import Theorems.hex_56.hex_ac.Thm_GroundTheory_Global_exists_ord_eq_one_valued
import Theorems.hex_44.hex_10.Thm_GroundTheory_Global_hasSum_artinLocalLog_artinLogL
import Theorems.hex_c5.hex_16.Thm_GroundTheory_Global_localComponent_uniformizer
import Theorems.hex_2a.hex_79.Thm_GroundTheory_Global_norm_absNorm_cpow_neg_lt_one
import Theorems.hex_77.hex_85.Thm_GroundTheory_Global_not_dvd_conductor_heckeCharacterOfChar_iff
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
namespace GroundTheory.Global
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    artinL K L (fun g ↦ (χ g : ℂ)) s = (heckeCharacterOfChar χ).LFunction s := by
  have h1 : HasProd (Complex.exp ∘ fun v ↦ artinLocalLog K L (fun g ↦ (χ g : ℂ)) s v)
      (artinL K L (fun g ↦ (χ g : ℂ)) s) :=
    (hasSum_artinLocalLog_artinLogL _ hs).cexp
  refine h1.unique ?_
  convert (heckeCharacterOfChar χ).LFunction_hasProd_all hs using 1
  funext v
  rw [Function.comp_apply, artinLocalLog_character χ v hs]
  set w := placeAbove (L := L) v
  split_ifs with hχ
  · have hv := (not_dvd_conductor_heckeCharacterOfChar_iff χ v w).2 hχ
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one_valued v
    have hc : (heckeCharacterOfChar χ).coeff v.asIdeal =
        χ (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) := by
      rw [HeckeCharacter.coeff_asIdeal_of_not_dvd _ hv,
        HeckeCharacter.idealCharacter_primeIdealUnit _ hv hπ,
        localComponent_uniformizer χ v w hχ hπ (IsArithFrobAt.arithFrobAt _ _ _)]
    have hne : 1 - (χ (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) : ℂ) *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro h
      have h2 : ‖(χ (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) : ℂ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, norm_coe_apply_eq_one, one_mul]
        exact norm_absNorm_cpow_neg_lt_one v hs
      rw [← sub_eq_zero.1 h, norm_one] at h2
      exact lt_irrefl _ h2
    rw [hc, Complex.exp_neg, Complex.exp_log hne]
  · have hv : v.asIdeal ∣ (heckeCharacterOfChar χ).conductor :=
      not_not.1 fun h ↦ hχ ((not_dvd_conductor_heckeCharacterOfChar_iff χ v w).1 h)
    rw [HeckeCharacter.coeff_asIdeal_of_dvd _ hv, zero_mul, sub_zero, inv_one, Complex.exp_zero]
end GroundTheory.Global
