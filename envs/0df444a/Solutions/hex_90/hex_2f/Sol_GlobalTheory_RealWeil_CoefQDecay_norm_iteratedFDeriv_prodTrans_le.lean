-- Prove2me | solution 1 for GlobalTheory.RealWeil.CoefQDecay.norm_iteratedFDeriv_prodTrans_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T04:33:45.465626+00:00
-- url     : https://prove2.me/submissions/b85df8cb-4f9d-4563-a3b5-b53da3209807

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffDecaySecondPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
open scoped FourierTransform ContDiff RealInnerProductSpace Real
noncomputable section
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.CoefQDecay
variable {n : ℕ}
namespace GlobalTheory.RealWeil.CoefQDecay
theorem _root_.solution (g g' : Sch (Fin n)) (p : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (prodTrans g g' p) x‖ ≤ derivBound g g' j x := by
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => g (x + p)) :=
    g.smooth'.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => starRingEnd ℂ (g' x)) :=
    Complex.conjCLE.contDiff.comp g'.smooth'
  refine (norm_iteratedFDeriv_mul_le h1 h2 x (n := j) (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have e1 : ‖iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin n) => g (x + p)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 i g := by
    rw [iteratedFDeriv_comp_add_right]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g i (x + p)
  have e2 : ‖iteratedFDeriv ℝ (j - i) (fun x : EuclideanSpace ℝ (Fin n) => starRingEnd ℂ (g' x)) x‖ =
      ‖iteratedFDeriv ℝ (j - i) g' x‖ := by
    have e : (fun x : EuclideanSpace ℝ (Fin n) => starRingEnd ℂ (g' x)) =
        (Complex.conjLIE : ℂ → ℂ) ∘ (g' : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    rw [e]
    exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) _ x _
  rw [e2]
  gcongr
end GlobalTheory.RealWeil.CoefQDecay
