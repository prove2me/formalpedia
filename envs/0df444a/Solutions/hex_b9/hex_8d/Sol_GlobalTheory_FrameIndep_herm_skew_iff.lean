-- Prove2me | solution 1 for GlobalTheory.FrameIndep.herm_skew_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:41.852124+00:00
-- url     : https://prove2.me/submissions/0a6b9d67-c0f3-478a-a87f-af26cf2d80fd

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {E : Type} [Field E] {r : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    (∀ u w, hermC τ G (A *ᵥ u) w + hermC τ G u (A *ᵥ w) = 0) ↔ IsSkew (G.map τ) A := by
  have key : ∀ u w, hermC τ G (A *ᵥ u) w + hermC τ G u (A *ᵥ w) =
      ∑ a, ∑ b, u a * (Aᵀ * G.map τ + G.map τ * cj A) a b * conj (w b) := by
    intro u w
    simp only [hermC, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun x _ => ?_))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  constructor
  · intro h
    unfold IsSkew
    ext a b
    have := h (Pi.single a 1) (Pi.single b 1)
    rw [key] at this
    simpa [Pi.single_apply] using this
  · intro h u w
    unfold IsSkew at h
    rw [key, h]; simp
end GlobalTheory.FrameIndep
