-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.det_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:29.839879+00:00
-- url     : https://prove2.me/submissions/a58b0163-1e80-4ed6-ac5f-8392045abf9b

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_UnRepCheck_isUnA_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution (c : E ≃ₐ[F] E) {n : ℕ} {G : Matrix (Fin n) (Fin n) E} (hG : G.det ≠ 0)
    {g : Matrix (Fin n) (Fin n) (RA F E)} (h : IsUnA c G g) :
    g.det * sg (FiniteAdeleRing (𝓞 F) F) c g.det = 1 := by
  have h1 := congrArg Matrix.det ((isUnA_iff c G g).1 h)
  have hu : IsUnit (fm F G).det := by
    have : (fm F G).det = (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E) G.det :=
      (AlgHom.map_det (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E) G).symm
    rw [this]; exact (IsUnit.mk0 _ hG).map _
  have h2 : (g.map (sg (FiniteAdeleRing (𝓞 F) F) c)).det = sg (FiniteAdeleRing (𝓞 F) F) c g.det :=
    (AlgHom.map_det (sg (FiniteAdeleRing (𝓞 F) F) c) g).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2] at h1
  apply hu.mul_left_cancel
  linear_combination h1
end GlobalTheory.UnRepCheck
