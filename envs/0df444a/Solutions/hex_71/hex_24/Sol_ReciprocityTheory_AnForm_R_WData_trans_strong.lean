-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.trans_strong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:38:45.075648+00:00
-- url     : https://prove2.me/submissions/4762adc1-0ec4-4027-8d98-022d601ba098

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_20.hex_0e.Thm_ReciprocityTheory_AnForm_R_WData_mem_basicOpen_iff
import Theorems.hex_27.hex_09.Thm_P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a
import Theorems.hex_f7.hex_e6.Thm_ReciprocityTheory_AnForm_R_AffPres_eval_coord_eq_val
import Theorems.hex_4f.hex_10.Thm_ReciprocityTheory_AnForm_R_AffPres_secHom_surj
import Theorems.hex_c2.hex_55.Thm_ReciprocityTheory_AnForm_R_exists_coord_fwd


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
theorem _root_.solution (c c' : w.Idx) (x : w.M) (hx : x ∈ w.src c ∩ w.src c') :
    ∃ (q : MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ)
      (F : Fin (w.pres c'.1 c'.2).n → MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ),
      eval (w.coord c x) q ≠ 0 ∧ ∀ y ∈ w.src c, eval (w.coord c y) q ≠ 0 →
        y ∈ w.src c' ∧ ∀ l, w.coord c' y l * eval (w.coord c y) q = eval (w.coord c y) (F l) := by
  have := w.lft
  obtain ⟨O, hxO, hO, q0, F0, hq0, hF0⟩ := exists_coord_fwd (𝟙 w.W) (Category.id_comp _)
    (w.pres c.1 c.2) (w.pres c'.1 c'.2).V (fun l => (w.pres c'.1 c'.2).secHom (X l)) x.1 hx.1 hx.2 x.2
  obtain ⟨f, hfO, hxf⟩ := (w.pres c.1 c.2).isAffineOpen_V'.exists_basicOpen_le ⟨x.1, hxO⟩ hx.1
  obtain ⟨h, rfl⟩ := (w.pres c.1 c.2).secHom_surj f
  have hxh := (w.mem_basicOpen_iff c x hx.1 h).mp hxf
  refine ⟨q0 * h, fun l => F0 l * h, ?_, ?_⟩
  · rw [eval_mul]
    rw [w.coord_of_mem c x hx.1] at hxh ⊢
    exact mul_ne_zero hq0 hxh
  · intro y hy hne
    rw [eval_mul] at hne
    have hyh : y.1 ∈ w.W.basicOpen ((w.pres c.1 c.2).secHom h) :=
      (w.mem_basicOpen_iff c y hy h).mpr (right_ne_zero_of_mul hne)
    have hyO : y.1 ∈ O := hfO hyh
    have hy' : y.1 ∈ (w.pres c'.1 c'.2).V := (hO hyO).2
    refine ⟨hy', fun l => ?_⟩
    have e1 : val (w.π ≫ toSpecC hP) ((w.pres c'.1 c'.2).secHom (X l)) y.1 hy' *
        eval ((w.pres c.1 c.2).coord y.1 hy) q0 = eval ((w.pres c.1 c.2).coord y.1 hy) (F0 l) :=
      (hF0 y.1 hy hy' hyO y.2).2 l
    rw [← (w.pres c'.1 c'.2).eval_coord_eq_val y.1 hy' y.2, eval_X] at e1
    rw [w.coord_of_mem c y hy, w.coord_of_mem c' y hy', eval_mul, eval_mul, ← e1]
    ring
end ReciprocityTheory.AnForm.R.WData
