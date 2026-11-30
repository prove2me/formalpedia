-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multi_eval_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:36.91063+00:00
-- url     : https://prove2.me/submissions/c07b4e33-d396-4070-a256-17cba1f31754

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_6c.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isRatSection_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 1)) (L : Fin (n + 1) → K → ℤ) :
    I V (n + 1) L = cycEval (fun W => I W n (Fin.init L))
      (ratDiv V (secNum F ι V (L (Fin.last n))) (secDen F ι V (L (Fin.last n)))) := by
  have hL : L = Fin.snoc (α := fun _ => K → ℤ) (Fin.init L) (L (Fin.last n)) :=
    (Fin.snoc_init_self L).symm
  conv_lhs => rw [hL]
  exact hI.2 V n (Fin.init L) (L (Fin.last n)) _ _ hV (isRatSection_sec hV.1 (L (Fin.last n)))
end ReciprocityTheory.ChartRestriction.G.AI.I1
