-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hf_mulVec_d509c46c35b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:19:18.38698+00:00
-- url     : https://prove2.me/submissions/3e418173-1c9f-426f-b651-263dc2f544d6

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    (J g : Matrix ι ι R) (x y : ι → R) :
    ReciprocityTheory.ChartRestriction.G.SA.hf σ J (g *ᵥ x) (g *ᵥ y) =
      ReciprocityTheory.ChartRestriction.G.SA.hf σ (gᵀ * J * g.map σ) x y := by
  have key : ∀ (A : Matrix ι ι R) (u v : ι → R),
      ReciprocityTheory.ChartRestriction.G.SA.hf σ A u v = u ⬝ᵥ (A *ᵥ (σ ∘ v)) := by
    intro A u v
    simp [ReciprocityTheory.ChartRestriction.G.SA.hf, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hσ : (σ ∘ (g *ᵥ y)) = g.map σ *ᵥ (σ ∘ y) := by
    ext i
    exact RingHom.map_mulVec σ g y i
  rw [key, key, hσ]
  conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rw [Matrix.mulVec_mulVec]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
