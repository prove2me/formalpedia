-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mem_projB_iff_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:31.703934+00:00
-- url     : https://prove2.me/submissions/a226660e-a3db-48fb-9b38-5b6776c26573

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_4f.hex_f6.Thm_P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_58.hex_1f.Thm_ReciprocityTheory_AnForm_R_gammaChart_symm_mk
import Theorems.hex_65.hex_37.Thm_ReciprocityTheory_AnForm_R_mem_projB_iff
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hD : IsMultiHomogIdeal D) (p : (k : K) → ι k) (y : projX P hP)
    (hy : y ∈ (chartOpen hP p).1) (hc : IsClosed ({y} : Set (projX P hP))) :
    y ∈ (projB P D hP : Set (projX P hP)) ↔
      ∀ f ∈ D, eval (fun q => val (toSpecC hP) (chartCoord hP p q) y hy) f = 0 := by
  have h1 := mem_projB_iff (P := P) (D := D) hP hD p y hy
  refine (SetLike.mem_coe.trans h1).trans (forall₂_congr fun f _ => ?_)
  rw [← val_eq_zero_iff (toSpecC hP) _ y hy hc, gammaChart_symm_mk,
    val_eval₂ (toSpecC hP) _ f y hy hc]
end ReciprocityTheory.AnForm.R
