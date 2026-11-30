-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.val_chart_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:53.249621+00:00
-- url     : https://prove2.me/submissions/553c64d0-ca2a-4dc4-90ce-50259ddf5604

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_4f.hex_f6.Thm_P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f
import Theorems.hex_58.hex_1f.Thm_ReciprocityTheory_AnForm_R_gammaChart_symm_mk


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
theorem _root_.solution (p : (k : K) → ι k) (a : Γ(projX P hP, (chartOpen hP p).1)) :
    ∃ f : MvPolynomial (Σ k, ι k) ℂ, ∀ (y : projX P hP) (hy : y ∈ (chartOpen hP p).1),
      IsClosed ({y} : Set (projX P hP)) →
      val (toSpecC hP) a y hy = eval (fun q => val (toSpecC hP) (chartCoord hP p q) y hy) f := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (gammaChart hP p a)
  refine ⟨f, fun y hy hc => ?_⟩
  have ha : a = eval₂ (constSec (toSpecC hP) (chartOpen hP p).1) (chartCoord hP p) f := by
    rw [← gammaChart_symm_mk, hf, RingEquiv.symm_apply_apply]
  rw [ha, val_eval₂ (toSpecC hP) _ f y hy hc]
end ReciprocityTheory.AnForm.R
