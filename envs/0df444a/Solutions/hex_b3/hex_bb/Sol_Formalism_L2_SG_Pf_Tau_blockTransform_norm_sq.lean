-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.blockTransform_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:10:28.311182+00:00
-- url     : https://prove2.me/submissions/f2a0fe35-2bb5-44d7-8579-87e1488461e8

import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

section
variable (I : AutInst) (j : ℕ)

theorem aux_pc (p : Σ _ : Fin j, Free.ChooseBasisIndex ℤ (𝓞 I.E)) :
    placeCoords I j (Pi.single p.1 (integralBasis I.E p.2)) = placeCoordsBasis I j p := by
  funext q
  have e : placeCoordsBasis I j p q = (Pi.basis (fun _ : Fin j => embeddingBasis I) p) q.1 q.2 := by
    unfold Formalism.L2.SG.Pf.Tau.placeCoordsBasis
    rw [Basis.map_apply]
    rfl
  rw [e, Pi.basis_apply]
  show I.φ q.2 ((Pi.single p.1 (integralBasis I.E p.2) : Fin j → I.E) q.1) = _
  by_cases h : q.1 = p.1
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    unfold Formalism.L2.SG.Pf.Tau.embeddingBasis
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
    rfl

theorem aux_bt (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ)
    (p : Σ _ : Fin j, Free.ChooseBasisIndex ℤ (𝓞 I.E)) :
    t8Th R (Pi.single p.1 (integralBasis I.E p.2)) = t8T R (t8B0 I j p) := by
  have h1 : t8B0 I j p = t8J I j (placeCoordsBasis I j p) := by
    unfold Formalism.L2.SG.Pf.Tau.t8B0
    rw [Basis.map_apply]
  have h2 : t8T R (t8J I j (placeCoordsBasis I j p)) = t8J I j (t8Rl R (placeCoordsBasis I j p)) := by
    show t8J I j (t8Rl R ((t8J I j).symm (t8J I j (placeCoordsBasis I j p)))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [h1, h2, ← aux_pc]
  rfl

theorem aux_nsq {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (e : Fin 2 × ι ≃ Fin d) (x : ι → ℂ) :
    ‖complexToEuclidean e x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have c : ∀ a : Fin 2 × ι, (complexToEuclidean e x) (e a) = ![(x a.2).re, (x a.2).im] a.1 := by
    intro a
    have : (complexToEuclidean e x) (e a) = ((Complex.basisOneI.smulTower (Pi.basisFun ℂ ι)).reindex e).repr x (e a) := rfl
    rw [this, Basis.repr_reindex_apply, e.symm_apply_apply]
    first
      | rw [Basis.smulTower_repr]
      | rw [Basis.smulTower_repr_mk]
    simp [Pi.basisFun_repr, Complex.coe_basisOneI_repr]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, c, c, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
variable (I : AutInst) (j : ℕ)
variable {I j}
theorem _root_.solution (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ) (a : Fin j → I.E) :
    ‖t8Th R a‖ ^ 2 = ∑ v, ∑ k, ‖(R v *ᵥ fun k' => I.φ v (a k')) k‖ ^ 2  := by
  have h : t8Th R a = complexToEuclidean (t8Eq I j) (t8Rl R (placeCoords I j a)) := rfl
  rw [h, aux_nsq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
  have e : t8Rl R (placeCoords I j a) (k, v) = (R v *ᵥ fun k' => I.φ v (a k')) k := by
    show (Matrix.blockDiagonal R *ᵥ placeCoords I j a) (k, v) = _
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Matrix.blockDiagonal_apply_eq]; rfl
    · intro w _ hw
      rw [Matrix.blockDiagonal_apply_ne _ _ _ hw.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]

