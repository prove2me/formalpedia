-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.lift_chartIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:24:15.735741+00:00
-- url     : https://prove2.me/submissions/c565f480-5726-494a-99ff-f33a329c4c2a

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_f4.hex_0d.Thm_ReciprocityTheory_AnForm_R_WData_pi_closed
import Theorems.hex_ce.hex_71.Thm_ReciprocityTheory_AnForm_R_WData_lift_val
import Theorems.hex_67.hex_24.Thm_ReciprocityTheory_AnForm_R_eval_val_chartCoord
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
theorem _root_.solution (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) :
    ∀ h ∈ chartIdeal P c.1, eval (fun q => eval (w.coord c x) (w.lift c q)) h = 0 := by
  intro h hh
  have e : (fun q => eval (w.coord c x) (w.lift c q)) =
      fun q => val (toSpecC hP) (chartCoord hP c.1 q) (w.π.base x.1) (w.pi_mem c x hx) :=
    funext (w.lift_val c x hx)
  rw [e, eval_val_chartCoord hP c.1 _ _ (w.pi_closed x), Ideal.Quotient.eq_zero_iff_mem.mpr hh, map_zero]
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) (chartOpen hP c.1).1 _ (w.pi_mem c x hx) (w.pi_closed x)
  rw [← hφ, map_zero]
end ReciprocityTheory.AnForm.R.WData
