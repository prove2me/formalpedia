-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.germ_lift_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:56.602579+00:00
-- url     : https://prove2.me/submissions/0e33ab73-c8e7-4e33-97b1-2107f57d0004

import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Theorems.hex_47.hex_1c.Thm_ReciprocityTheory_AnForm_R_WData_jacobsonSpace_W
import Theorems.hex_c7.hex_b5.Thm_ReciprocityTheory_AnForm_R_WData_eval_bind_lift_ne_zero
import Theorems.hex_20.hex_0e.Thm_ReciprocityTheory_AnForm_R_WData_mem_basicOpen_iff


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
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (hD : IsMultiHomogIdeal D)
    (f : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ) (hf : IsMultiHomog f a)
    (hzero : ∀ z ∈ conePts P, eval z f = 0 → z ∈ conePts D)
    (c : w.Idx) (x : w.W) (hx : x ∈ (w.pres c.1 c.2).V)
    (hxB : w.π.base x ∉ (projB P D hP : Set (projX P hP))) :
    IsUnit (w.W.presheaf.germ _ x hx ((w.pres c.1 c.2).secHom (bind₁ (w.lift c) f))) := by
  haveI := w.jacobsonSpace_W
  refine (w.W.mem_basicOpen _ x hx).mp ?_
  by_contra hxs
  let U : w.W.Opens := (w.pres c.1 c.2).V ⊓ w.π ⁻¹ᵁ projBCompl P D hP
  have hZ : (closure {x} ∩ (U : Set w.W)).Nonempty := ⟨x, subset_closure rfl, hx, hxB⟩
  have hZlc : IsLocallyClosed (closure {x} ∩ (U : Set w.W)) :=
    isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed
  obtain ⟨y, ⟨hyx, hyV, hyB⟩, hyc⟩ := nonempty_inter_closedPoints hZ hZlc
  have hys : y ∉ w.W.basicOpen ((w.pres c.1 c.2).secHom (bind₁ (w.lift c) f)) := by
    intro hm
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hyx _ (w.W.basicOpen _).isOpen hm
    rw [Set.mem_singleton_iff.mp hz] at hzU
    exact hxs hzU
  apply w.eval_bind_lift_ne_zero hD f hzero c ⟨y, hyc⟩ hyV hyB
  by_contra hne
  exact hys ((w.mem_basicOpen_iff c ⟨y, hyc⟩ hyV _).mpr hne)
end ReciprocityTheory.AnForm.R.WData
