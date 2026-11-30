-- Prove2me | solution 1 for GlobalTheory.Harm.exists_det_eq_smul_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:11:39.307537+00:00
-- url     : https://prove2.me/submissions/8fb8cce4-04ce-401f-afca-b3fbaaf0dd9e

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution {A M ι : Type*} [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (L : ι → M →ₗ[R] A) (v w : ι → M)
    (h : ∀ b, v b ∈ Submodule.span R (Set.range w)) :
    ∃ r : R, (Matrix.of fun a b => L a (v b)).det = r • (Matrix.of fun a b => L a (w b)).det := by
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun R).mp (h b)
  refine ⟨(Matrix.of c).det, ?_⟩
  have : (Matrix.of fun a b => L a (v b)) =
      (Matrix.of fun a b => L a (w b)) * ((algebraMap R A).mapMatrix (Matrix.of c))ᵀ := by
    ext a b
    simp [← hc b, Matrix.mul_apply, Algebra.smul_def, mul_comm]
  rw [this, det_mul, det_transpose, ← RingHom.map_det, Algebra.smul_def, mul_comm]
end GlobalTheory.Harm
