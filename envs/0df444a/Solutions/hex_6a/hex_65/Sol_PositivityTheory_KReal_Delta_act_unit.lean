-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.act_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:19.531165+00:00
-- url     : https://prove2.me/submissions/cbd4e30c-53ee-4120-913c-11c8e3e8ddf0

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a b : Ix p q) :
    fockAct1 p q r s (Eab a b) = ∑ c : Ix r s, omE ((a, c) : Ln p q r s) (b, c) := by
  simp only [fockAct1, LinearMap.comp_apply, LinearMap.flip_apply, kroneckerMapBilinear_apply_apply, omAct,
    LinearMap.sum_apply, LinearMap.smulRight_apply, entryLinearMap_apply]
  rw [Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Eab, Matrix.single_apply, Matrix.one_apply, LinearMap.mul_apply']
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single (b, c)]
    · simp
    · rintro ⟨x2, d⟩ _ hl
      by_cases h1 : b = x2 <;> by_cases h2 : c = d <;> simp_all
    · simp
  · intro x1 _ hx
    simp [Ne.symm hx]
  · simp
end PositivityTheory.KReal.Delta
