-- Prove2me | solution 1 for GlobalTheory.DefLift.mem_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:47:37.891252+00:00
-- url     : https://prove2.me/submissions/4b80e4c5-8683-40db-9088-aa23054ccb16

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMapStatement
import Definitions.hex_1a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnHighestRowIntertwinersProportionalStatement
import Definitions.hex_40.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjointStatement
import Definitions.hex_53.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomiaStatement
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDegreeBoundOfRowUnitaryInvariantPairingStatement
import Definitions.hex_88.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducibleStatement
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducibStatement
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuousStatement
import Definitions.hex_5a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralInvariantRealTranslateStatement
import Definitions.hex_cc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitutionStatement
import Definitions.hex_65.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMultTOfEquivariantStatement
import Definitions.hex_33.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEquiStatement
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsLevelCharacterConditionsHold
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultiplicityLiftLastChainStep
import Theorems.hex_3d.hex_b4.Thm_GlobalTheory_DefLift_colSub_rowSub
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_DefLift_rowSub_rowSub_inv
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_DefLift_utr_utr
import Theorems.hex_29.hex_a8.Thm_GlobalTheory_T_columnHighest_rowIntertwiners_proportional
import Theorems.hex_0c.hex_65.Thm_GlobalTheory_T_exists_bilinearFischerPairing_matrixEntryPolynomialRing
import Theorems.hex_7d.hex_e0.Thm_GlobalTheory_T_exists_colStable_complement_of_lt
import Theorems.hex_ae.hex_bc.Thm_GlobalTheory_T_exists_column_highest_weight_polynomial_map
import Theorems.hex_e5.hex_b4.Thm_GlobalTheory_T_exists_degree_bound_of_rowUnitary_invariant_pairing
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.DefLift
section Algebra
open Matrix
variable {ι : Type} {m n : ℕ}
variable [Fintype ι] {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
theorem mem_of_intertwiner (hnm : n ≤ m) {π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X} (hπ : IrrFam π)
    (U : Submodule ℂ (X →ₗ[ℂ] Pol ι m n)) (hU0 : U ≠ ⊥)
    (hU : ∀ Φ ∈ U, ∀ τ u x, Φ (π τ u x) = rowSub n τ u (Φ x)) (hst : ∀ Φ ∈ U, ∀ τ g, colSub m τ g ∘ₗ Φ ∈ U)
    (Φ : X →ₗ[ℂ] Pol ι m n) (hΦ : ∀ τ u x, Φ (π τ u x) = rowSub n τ u (Φ x)) : Φ ∈ U := by
  let W : Submodule ℂ (X →ₗ[ℂ] Pol ι m n) :=
    { carrier := {Ψ | ∀ τ u x, Ψ (π τ u x) = rowSub n τ u (Ψ x)}
      add_mem' := fun ha hb τ u x => by simp only [LinearMap.add_apply, map_add, ha τ u x, hb τ u x]
      zero_mem' := fun τ u x => by simp
      smul_mem' := fun c _ ha τ u x => by simp only [LinearMap.smul_apply, map_smul, ha τ u x] }
  have hW : ∀ Ψ ∈ W, ∀ τ g, colSub m τ g ∘ₗ Ψ ∈ W := fun Ψ h τ g ρ u x => by
    simp only [LinearMap.comp_apply, h ρ u x, colSub_rowSub]
  by_contra hn
  obtain ⟨U', h0, hle, hd, hst'⟩ := GlobalTheory.T.exists_colStable_complement_of_lt ι m n X U W hst hW (lt_of_le_of_ne hU fun e => hn (e ▸ hΦ))
  obtain ⟨Φ₁, h1, h1', a1, μ, b1⟩ := GlobalTheory.T.exists_column_highest_weight_polynomial_map ι m n X U' h0 hst'
  obtain ⟨Φ₂, h2, h2', a2, μ', b2⟩ := GlobalTheory.T.exists_column_highest_weight_polynomial_map ι m n X U hU0 hst
  obtain ⟨r, hr⟩ := GlobalTheory.T.columnHighest_rowIntertwiners_proportional ι m n hnm X π hπ Φ₁ Φ₂ μ μ' h1' (fun τ u x => ⟨hle h1 τ u x, hU _ h2 τ u x⟩)
    (fun τ k l h => ⟨a1 τ k l h, a2 τ k l h⟩) fun τ k => ⟨b1 τ k, b2 τ k⟩
  have : Φ₂ ∈ U ⊓ U' := ⟨h2, hr ▸ U'.smul_mem r h1⟩
  rw [hd] at this
  exact h2' this
end Algebra
end GlobalTheory.DefLift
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
noncomputable section
open GlobalTheory GlobalTheory.DefLift
open Matrix
variable {ι : Type} {m n : ℕ}
variable [Fintype ι] {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
theorem solution (hnm : n ≤ m) {π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X} (hπ : IrrFam π)
    (U : Submodule ℂ (Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ)) (hU0 : U ≠ ⊥)
    (hU : ∀ β ∈ U, ∀ τ u P x, β (rowSub n τ u P) (π τ u x) = β P x) (hst : ∀ β ∈ U, ∀ τ g, β ∘ₗ colSub m τ g ∈ U)
    (β : Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ) (hβ : ∀ τ u P x, β (rowSub n τ u P) (π τ u x) = β P x) : β ∈ U := by
  obtain ⟨B, hB0, hBt, hBr⟩ := GlobalTheory.T.exists_bilinearFischerPairing_matrixEntryPolynomialRing ι m n
  have hinj : Function.Injective B.flip := (injective_iff_map_eq_zero _).2 fun Q h => hB0 Q fun P => LinearMap.congr_fun h P
  let Θ : (X →ₗ[ℂ] Pol ι m n) →ₗ[ℂ] (Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ) :=
    { toFun := fun Φ => B.compl₂ Φ
      map_add' := fun a b => LinearMap.ext₂ fun P x => by simp
      map_smul' := fun c a => LinearMap.ext₂ fun P x => by simp }
  have hrow : ∀ τ u P Q, B (rowSub n τ u P) Q = B P (rowSub n τ (utr u) Q) := fun τ u P Q => by
    simp only [rowSub, AlgHom.toLinearMap_apply, hBt, Matrix.transpose_one]
    refine congrArg (fun b => B P (subst (fun _ => 1) b Q)) (funext fun ρ => ?_)
    split_ifs
    · rfl
    · exact Matrix.transpose_one
  have hcol : ∀ τ g P Q, B (colSub m τ (utr g) P) Q = B P (colSub m τ g Q) := fun τ g P Q => by
    simp only [colSub, AlgHom.toLinearMap_apply, hBt, Matrix.transpose_one]
    refine congrArg (fun a => B P (subst a (fun _ => 1) Q)) (funext fun ρ => ?_)
    split_ifs
    · rfl
    · exact Matrix.transpose_one
  have hrep : ∀ γ : Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ, (∀ τ u P x, γ (rowSub n τ u P) (π τ u x) = γ P x) → ∃ Φ, Θ Φ = γ := by
    intro γ hγ
    obtain ⟨d, hd⟩ := GlobalTheory.T.exists_degree_bound_of_rowUnitary_invariant_pairing ι m n X π γ hγ
    have hx : ∀ x, γ.flip x ∈ LinearMap.range B.flip := fun x => by
      obtain ⟨Q, hQ⟩ := hBr (γ.flip x) d fun α hα => by rw [LinearMap.flip_apply, hd α hα]; rfl
      exact ⟨Q, LinearMap.ext hQ⟩
    refine ⟨(LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ γ.flip.codRestrict _ hx, ?_⟩
    refine LinearMap.ext₂ fun P x => ?_
    exact LinearMap.congr_fun (LinearEquiv.ofInjective_symm_apply B.flip (h := hinj) ⟨_, hx x⟩) P
  have hint : ∀ Φ, (∀ τ u P x, Θ Φ (rowSub n τ u P) (π τ u x) = Θ Φ P x) →
      ∀ τ u x, Φ (π τ (utr u⁻¹) x) = rowSub n τ u (Φ x) := fun Φ h τ u x => by
    have e : rowSub n τ u⁻¹ (Φ (π τ (utr u⁻¹) x)) = Φ x :=
      hinj (LinearMap.ext fun P => (hrow τ (utr u⁻¹) P _).symm.trans (h τ (utr u⁻¹) P x))
    rw [← e, rowSub_rowSub_inv]
  have hπ' : IrrFam fun τ u => π τ (utr u⁻¹) := fun V hV => hπ V fun τ u x hx => by
    have := hV τ (utr u)⁻¹ x hx
    simpa only [inv_inv, utr_utr] using this
  obtain ⟨Φ, rfl⟩ := hrep β hβ
  refine mem_of_intertwiner hnm hπ' (U.comap Θ) ?_ (fun Ψ h => hint Ψ (hU _ h)) (fun Ψ h τ g => ?_) Φ (hint Φ hβ)
  · obtain ⟨γ, hγ, hγ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    obtain ⟨Ψ, rfl⟩ := hrep γ (hU γ hγ)
    exact (Submodule.ne_bot_iff _).2 ⟨Ψ, hγ, fun e => hγ0 (by rw [e, map_zero])⟩
  · have e : Θ (colSub m τ g ∘ₗ Ψ) = Θ Ψ ∘ₗ colSub m τ (utr g) := by
      refine LinearMap.ext₂ fun P x => ?_
      exact (hcol τ g P (Ψ x)).symm
    rw [Submodule.mem_comap, e]
    exact hst _ h τ _
