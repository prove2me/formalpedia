-- Prove2me | solution 1 for GlobalTheory.FlatFibre.herm_self_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:57.256298+00:00
-- url     : https://prove2.me/submissions/7f76a270-66c6-437d-829b-8357286d570a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution (T : Matrix (Fin g) (Fin g) ℂ) (hT : (T.map Complex.im).PosDef)
    {v : Fin g → ℂ} (hv : v ≠ 0) : 0 < (herm T v v).re := by
  set Yi := (T.map Complex.im)⁻¹ with hYi
  have hpd : Yi.PosDef := hT.inv
  set a : Fin g → ℝ := fun i => (v i).im
  set b : Fin g → ℝ := fun i => (v i).re
  have hu_re : ∀ i, ((v ᵥ* Yi.map (fun t : ℝ => (t : ℂ))) i).re = (b ᵥ* Yi) i := by
    intro i
    simp [Matrix.vecMul, dotProduct, Complex.re_sum, b]
  have hu_im : ∀ i, ((v ᵥ* Yi.map (fun t : ℝ => (t : ℂ))) i).im = (a ᵥ* Yi) i := by
    intro i
    simp [Matrix.vecMul, dotProduct, Complex.im_sum, a]
  have hh : (herm T v v).re = b ⬝ᵥ (Yi *ᵥ b) + a ⬝ᵥ (Yi *ᵥ a) := by
    rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_comm (b ᵥ* Yi),
      dotProduct_comm (a ᵥ* Yi)]
    simp only [herm, ← hYi]
    simp only [dotProduct, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, hu_re, hu_im, a, b]
    ring
  have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Yi *ᵥ x) := fun x => by
    simpa using hpd.posSemidef.dotProduct_mulVec_nonneg x
  rw [hh]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hv
      funext i
      apply Complex.ext
      · simpa [b] using congrFun hb i
      · simpa [a] using congrFun ha i
    have := hpd.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [hnn a]
  · have := hpd.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [hnn b]
end GlobalTheory.FlatFibre
