-- Prove2me | solution 1 for GlobalTheory.PolFan.StarOnCell.mul_starDepth_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:10:13.640192+00:00
-- url     : https://prove2.me/submissions/0e1abfc1-ced4-42da-86e9-54ef3bf886ad

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCell
import Theorems.hex_7f.hex_c6.Thm_GlobalTheory_PolFan_StarOnCell_ell_of_eq
import Theorems.hex_d5.hex_52.Thm_GlobalTheory_PolFan_StarOnCell_ell_of_sub_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f2.hex_f4.Thm_GlobalTheory_PolFan_evalR_starDepth_le
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarOnCell
variable {O : Type} [CommRing O] {bar : O → O} {ψ w : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
namespace GlobalTheory.PolFan.StarOnCell
theorem _root_.solution (hγ : IsCell bar ψ γ) {β₀ : LinearMap.BilinForm ℤ X}
    (huniq : ∀ v ∈ balForms bar X, (∀ y, 0 ≤ v y y) → w.evalZ v = 1 → InRCone γ v → v = β₀)
    (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (hh : ∀ j, 0 ≤ h (γ j)) (hpos : 0 < h β₀)
    {β : LinearMap.BilinForm ℤ X} (hβ : InRCone γ β) :
    (h β₀ : ℝ) * (starDepth bar ψ w).evalZ β ≤ h β := by
  obtain ⟨c, hc, e⟩ := hβ
  have hpos' : (0 : ℝ) < h β₀ := by exact_mod_cast hpos
  have hhβ : (0 : ℝ) ≤ h β := by
    rw [ell_of_eq h e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by exact_mod_cast hh i)
  have key := evalR_starDepth_le O bar ψ w X m γ (toReal β) ((h β : ℝ) / h β₀) hγ ⟨c, hc, e⟩
    (div_nonneg hhβ hpos'.le) (fun v hv hvp hwv hvin t ht hrest => by
      obtain rfl := huniq v hv hvp hwv hvin
      obtain ⟨d, hd, hrel⟩ := ell_of_sub_mem h hrest
      rw [le_div_iff₀ hpos']
      have : (0 : ℝ) ≤ ∑ j, d j * h (γ j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hd j) (by exact_mod_cast hh j)
      linarith)
  rw [evalR_toReal] at key
  calc (h β₀ : ℝ) * (starDepth bar ψ w).evalZ β ≤ h β₀ * ((h β : ℝ) / h β₀) :=
        mul_le_mul_of_nonneg_left key hpos'.le
    _ = h β := by field_simp
end GlobalTheory.PolFan.StarOnCell
