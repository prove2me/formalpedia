-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:29.930687+00:00
-- url     : https://prove2.me/submissions/d1751152-8f5e-458a-ac6f-9941ecb9e507

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Theorems.hex_c9.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
variable {Em : Type} [Field Em] [NumberField Em]
open Classical
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution {N : ℕ} (f : (Fin N → Em) →+ (Fin N → Em) →+ ℝ) {I : Submodule (𝓞 Em) (Fin N → Em)}
    {ρ : ℕ} {v : Fin ρ → Fin N → Em} (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em}
    (hb : IsZBasis I b) :
    (Matrix.of fun p q => f (towerZBasis hv.2.2.1 p : Fin N → Em) (towerZBasis hv.2.2.1 q : Fin N → Em)).det =
      ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) ^ 2 *
        (Matrix.of fun k l => f (b k) (b l)).det := by
  classical
  have hli := hv.2.2.1
  set J := Submodule.span (𝓞 Em) (Set.range v)
  have hJI : J.toAddSubgroup ≤ I.toAddSubgroup :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hv.2.1 a)
  have hm : Fintype.card (Fin m) = Fintype.card (Fin ρ × (Em →+* ℂ)) := by
    rw [Fintype.card_fin, card_zBasis_eq_mul_finrank hv hb, Fintype.card_prod, Fintype.card_fin,
      NumberField.Embeddings.card]
  let e : Fin m ≃ Fin ρ × (Em →+* ℂ) := Fintype.equivOfCardEq hm
  have hspanI : Submodule.span ℤ (Set.range b) = I.toAddSubgroup.toIntSubmodule := by
    ext x
    exact (hb.2 x).symm
  let B₂ : Basis (Fin ρ × (Em →+* ℂ)) ℤ I.toAddSubgroup.toIntSubmodule :=
    ((Basis.span hb.1).map (LinearEquiv.ofEq _ _ hspanI)).reindex e
  have hB₂ : ∀ k, (B₂ k : Fin N → Em) = b (e.symm k) := by
    intro k
    simp only [B₂, Basis.reindex_apply, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  let eJ : J ≃+ J.toAddSubgroup.toIntSubmodule :=
    { toFun := fun x => ⟨x, x.2⟩, invFun := fun x => ⟨x, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  let B₁ : Basis (Fin ρ × (Em →+* ℂ)) ℤ J.toAddSubgroup.toIntSubmodule :=
    (towerZBasis hli).map eJ.toIntLinearEquiv
  have hidx := AddSubgroup.relIndex_eq_natAbs_det J.toAddSubgroup I.toAddSubgroup hJI B₁ B₂
  rw [Basis.det_apply] at hidx
  set M := B₂.toMatrix fun i => (⟨B₁ i, hJI (SetLike.coe_mem _)⟩ : I.toAddSubgroup.toIntSubmodule)
  have hexp : ∀ p, (towerZBasis hli p : Fin N → Em) = ∑ k, M k p • b (e.symm k) := by
    intro p
    have h := congrArg Subtype.val (B₂.sum_repr ⟨B₁ p, hJI (SetLike.coe_mem _)⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB₂] at h
    have hB₁ : (B₁ p : Fin N → Em) = towerZBasis hli p := rfl
    rw [← hB₁, ← h]
    rfl
  have hgram : (Matrix.of fun p q => f (towerZBasis hli p : Fin N → Em) (towerZBasis hli q : Fin N → Em)) =
      (M.map (Int.cast : ℤ → ℝ))ᵀ * (Matrix.of fun k l => f (b k) (b l)).submatrix e.symm e.symm *
        M.map (Int.cast : ℤ → ℝ) := by
    ext p q
    rw [Matrix.of_apply, hexp p, hexp q]
    simp only [map_sum, map_zsmul, AddMonoidHom.finset_sum_apply, AddMonoidHom.coe_smul, Pi.smul_apply]
    simp only [zsmul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hc : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det M
    simpa using this.symm
  rw [hgram, det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hidx, Nat.cast_natAbs,
    Int.cast_abs, sq_abs, hc]
  ring
end GroundTheory.Heights₂.Heights.NineStatements
