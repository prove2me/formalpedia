-- Prove2me | solution 1 for GlobalTheory.SW.exists_family_invariant_of_fockInner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:00.589924+00:00
-- url     : https://prove2.me/submissions/22c26771-8538-4eb7-b33e-fde8fcc6d083

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Theorems.hex_5c.hex_b0.Thm_GlobalTheory_SW_sum_mul_conj_orthonormalBasis
import Theorems.hex_6e.hex_0e.Thm_GlobalTheory_MvPoly_fockInner_conj_symm
import Theorems.hex_4e.hex_f3.Thm_GlobalTheory_MvPoly_fockInner_self
import Theorems.hex_14.hex_a7.Thm_GlobalTheory_MvPoly_fockNormSq_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
namespace GlobalTheory.SW
theorem _root_.solution {σ : Type} (W : Submodule ℂ (MvPolynomial σ ℂ))
    [FiniteDimensional ℂ W] (hW : W ≠ ⊥) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial σ ℂ), (∀ j, P j ∈ W) ∧ (∃ j, P j ≠ 0) ∧
      ∀ f : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ, (∀ Q ∈ W, f Q ∈ W) →
        (∀ Q Q', MvPoly.fockInner (f Q) (f Q') = MvPoly.fockInner Q Q') →
        ∀ l l' : MvPolynomial σ ℂ →ₗ[ℂ] ℂ,
          ∑ j, l (f (P j)) * conj (l' (f (P j))) = ∑ j, l (P j) * conj (l' (P j)) := by
  let cr : InnerProductSpace.Core ℂ W :=
    { inner := fun x y => MvPoly.fockInner (y : MvPolynomial σ ℂ) x
      conj_inner_symm := fun x y => MvPoly.fockInner_conj_symm _ _
      re_inner_nonneg := fun x => by
        rw [MvPoly.fockInner_self, RCLike.ofReal_re]; exact MvPoly.fockNormSq_nonneg _
      add_left := fun x y z => MvPoly.fockInner_add_right _ _ _
      smul_left := fun x y r => MvPoly.fockInner_smul_right _ _ _
      definite := fun x hx => by
        rw [MvPoly.fockInner_self] at hx
        exact Subtype.ext (MvPoly.fockNormSq_eq_zero.mp (RCLike.ofReal_eq_zero.mp hx)) }
  letI : NormedAddCommGroup W := cr.toNormedAddCommGroup
  letI : InnerProductSpace ℂ W := InnerProductSpace.ofCore cr.toCore
  let b := stdOrthonormalBasis ℂ W
  have hpos : 0 < Module.finrank ℂ W := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]; exact hW
  refine ⟨_, fun j => b j, fun j => (b j).2, ⟨⟨0, hpos⟩, fun e => ?_⟩, fun f hf hi l l' => ?_⟩
  · exact b.orthonormal.ne_zero _ (Subtype.ext e)
  · let U : W →ₗᵢ[ℂ] W := (f.restrict hf).isometryOfInner fun x y => hi _ _
    exact sum_mul_conj_orthonormalBasis (b.map (U.toLinearIsometryEquiv rfl)) b
      (l ∘ₗ W.subtype) (l' ∘ₗ W.subtype)
end GlobalTheory.SW
