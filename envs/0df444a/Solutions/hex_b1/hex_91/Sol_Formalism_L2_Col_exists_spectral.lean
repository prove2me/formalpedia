-- Prove2me | solution 1 for Formalism.L2.Col.exists_spectral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:50:38.432536+00:00
-- url     : https://prove2.me/submissions/46d51d5b-03ca-4229-8e49-ce334f7ab4ca

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsUnit X.det) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ (∀ i, 0 < l i) ∧
      Xᴴ * X = V * diagonal (fun i => ((l i : ℝ) : ℂ)) * Vᴴ := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self X
  have hinj : Function.Injective X.mulVec := by
    first
    | exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det X).mpr hX)
    | exact (Matrix.mulVec_injective_iff_isUnit).2 ((Matrix.isUnit_iff_isUnit_det X).2 hX)
  have hP : (Xᴴ * X).PosDef := Matrix.PosDef.conjTranspose_mul_self X hinj
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), hH.eigenvalues, ?_, ?_,
    fun i => hP.eigenvalues_pos i, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h1
  · have h1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h1
  · conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
end Formalism.L2.Col
