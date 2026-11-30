-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.val_chartCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:52.726894+00:00
-- url     : https://prove2.me/submissions/8e2aa1ad-ae0e-4ea7-89cb-5b2f7b2e4ec5

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_49.hex_19.Thm_ReciprocityTheory_AnForm_R_WData_isClosed_image
import Theorems.hex_31.hex_2c.Thm_ReciprocityTheory_AnForm_R_WData_lift_eval_eq_val
import Theorems.hex_4f.hex_2b.Thm_ReciprocityTheory_AnForm_R_WData_mem_chartOpen_iff
import Theorems.hex_ba.hex_d5.Thm_ReciprocityTheory_AnForm_R_chartCoord_overlap
import Theorems.hex_9a.hex_81.Thm_ReciprocityTheory_AnForm_R_val_restrict
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom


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
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) (p : (k : K) → ι k)
    (hp : w.π.base x.1 ∈ (chartOpen hP p).1) (q : Σ k, ι k) :
    val (toSpecC hP) (chartCoord hP p q) (w.π.base x.1) hp =
      affCoord p (fun q => eval (w.coord c x) (w.lift c q)) q := by
  have hxc : w.π.base x.1 ∈ (chartOpen hP c.1).1 := w.le_pres c.1 c.2 hx
  have hcl := w.isClosed_image c x hx
  have hboth : w.π.base x.1 ∈ (chartOpen hP p).1 ⊓ (chartOpen hP c.1).1 := ⟨hp, hxc⟩
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) _ (w.π.base x.1) hboth hcl
  have h := congrArg φ (chartCoord_overlap hP p c.1 q)
  rw [map_mul, hφ, hφ, hφ, val_restrict, val_restrict, val_restrict] at h
  rw [← w.lift_eval_eq_val c x hx, ← w.lift_eval_eq_val c x hx] at h
  have hne : eval (w.coord c x) (w.lift c ⟨q.1, p q.1⟩) ≠ 0 :=
    (w.mem_chartOpen_iff c x hx p).1 hp q.1
  rw [affCoord]
  exact eq_div_of_mul_eq hne h
end ReciprocityTheory.AnForm.R.WData
