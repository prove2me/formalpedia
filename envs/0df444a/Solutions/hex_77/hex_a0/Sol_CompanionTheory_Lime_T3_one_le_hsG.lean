-- Prove2me | solution 1 for CompanionTheory.Lime.T3.one_le_hsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:03.289088+00:00
-- url     : https://prove2.me/submissions/5ff4e113-5adf-4399-9789-81a50d4500a7

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Bool} (g : UJ ε) : 1 ≤ hsG g := by
  let j : Fin n := ⟨0, hn⟩
  have hg : inUJ ε (coeMatrixAlt ε g) := g.2
  have h1 := congrFun (congrFun hg j) j
  have h2 : ((coeMatrixAlt ε g)ᴴ * Jm ε * coeMatrixAlt ε g) j j =
      ∑ i, (if ε i then 1 else -1) * (((‖coeMatrixAlt ε g i j‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [Jm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.conj_mul' (coeMatrixAlt ε g i j)
    split_ifs <;> simp [← this]
  have h3 : ‖Jm ε j j‖ = 1 := by simp only [Jm, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  have h4 : (1 : ℝ) ≤ ∑ i, ‖coeMatrixAlt ε g i j‖ ^ 2 := by
    rw [← h3, ← h1, h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    split_ifs <;> simp
  refine h4.trans ?_
  show _ ≤ ∑ i, ∑ k, ‖coeMatrixAlt ε g i k‖ ^ 2
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun k => ‖coeMatrixAlt ε g i k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ j)
end CompanionTheory.Lime.T3
