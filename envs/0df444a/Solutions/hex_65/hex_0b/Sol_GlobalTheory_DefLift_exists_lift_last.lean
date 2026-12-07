-- Prove2me | solution 1 for GlobalTheory.DefLift.exists_lift_last
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:09:16.242908+00:00
-- url     : https://prove2.me/submissions/aeb5ab1c-0dd4-47f8-b69e-3439c7d83f2a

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
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_a9.hex_44.Thm_GlobalTheory_Chain_SourceLaw_isLift_of_mem
import Theorems.hex_44.hex_67.Thm_GlobalTheory_Chain_SourceLaw_isLift_one
import Theorems.hex_cd.hex_e4.Thm_GlobalTheory_Chain_SourceLaw_law_of_pair
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_exists_unfr
import Theorems.hex_82.hex_f6.Thm_GlobalTheory_DefLift_AllPlus_posDef
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_unfr_mem
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_DefLift_allPlus_of_le
import Theorems.hex_83.hex_87.Thm_GlobalTheory_DefLift_exists_trilinear
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_DefLift_isFockVacAt_stepVec
import Theorems.hex_79.hex_97.Thm_GlobalTheory_DefLift_mem_of_intertwiner
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_DefLift_rowSub_rowSub_inv
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_DefLift_utr_utr
import Theorems.hex_ab.hex_8f.Thm_GlobalTheory_DefLiftMult_actT_tprod
import Theorems.hex_6d.hex_52.Thm_GlobalTheory_DefLiftMult_isDefinite
import Theorems.hex_cc.hex_d0.Thm_GlobalTheory_DefLiftMult_rTr_mem
import Theorems.hex_5a.hex_d2.Thm_GlobalTheory_DefiniteEnd_endForms
import Theorems.hex_12.hex_29.Thm_GlobalTheory_DefiniteEnd_exists_sobCont
import Theorems.hex_94.hex_3a.Thm_GlobalTheory_DefiniteEnd_isCuspFun_of_definite
import Theorems.hex_96.hex_ae.Thm_GlobalTheory_DefiniteForms_autFunDefIffSm
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_FiniteFock_om_pureTensorO_of_finite
import Theorems.hex_30.hex_86.Thm_GlobalTheory_FiniteFock_pureTensorO_one
import Theorems.hex_b8.hex_96.Thm_GlobalTheory_GoodFiniteDim_exists_open_subgroup
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_c5.hex_95.Thm_GlobalTheory_T_definiteThetaIntegral_integrable_continuous
import Theorems.hex_1e.hex_92.Thm_GlobalTheory_T_definiteThetaIntegral_invariant_real_translate
import Theorems.hex_a1.hex_14.Thm_GlobalTheory_T_definiteUnitary_realPoints_act_fock_substitution
import Theorems.hex_0c.hex_65.Thm_GlobalTheory_T_exists_bilinearFischerPairing_matrixEntryPolynomialRing
import Theorems.hex_e5.hex_b4.Thm_GlobalTheory_T_exists_degree_bound_of_rowUnitary_invariant_pairing
import Theorems.hex_23.hex_a8.Thm_GlobalTheory_T_finiteDimensional_smooth_irreducible_of_allPlus
import Theorems.hex_37.hex_04.Thm_GlobalTheory_T_lastVector_lift_pair_flagLevel_characters
import Theorems.hex_48.hex_93.Thm_GlobalTheory_T_multiplicitySpace_definite_continuous_invariant_equivariant
import Theorems.hex_91.hex_7f.Thm_GlobalTheory_T_tensorProduct_definiteUnitary_localModels_irreducible
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_thetaKO_continuous_and_rat_invariant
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
theorem mem_of_invariant (hnm : n ≤ m) {π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X} (hπ : IrrFam π)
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
end Algebra
end GlobalTheory.DefLift
end
end
section
noncomputable section
namespace GlobalTheory.DefLift
section Algebra
open Matrix
variable {ι : Type} {m n : ℕ}
variable [Fintype ι] {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
theorem exists_factor (hnm : n ≤ m) {π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X} (hπ : IrrFam π)
    {Y Z : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (ρ : ι → Matrix.unitaryGroup (Fin n) ℂ → Module.End ℂ Y) (It : Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] Y) (h0 : It ≠ 0)
    (hinv : ∀ τ u P x, It (rowSub n τ u P) (π τ u x) = It P x)
    (heq : ∀ τ g P x, It (colSub m τ g P) x = ρ τ g (It P x)) (B : Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] Z)
    (hB : ∀ τ u P x, B (rowSub n τ u P) (π τ u x) = B P x) : ∃ L : Y →ₗ[ℂ] Z, ∀ P x, L (It P x) = B P x := by
  let Θ : Module.Dual ℂ Y →ₗ[ℂ] (Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ) :=
    { toFun := fun l => It.compr₂ l
      map_add' := fun a b => LinearMap.ext₂ fun P x => by simp
      map_smul' := fun c a => LinearMap.ext₂ fun P x => by simp }
  have key : ∀ l : Module.Dual ℂ Z, ∃ l' : Module.Dual ℂ Y, ∀ P x, l' (It P x) = l (B P x) := fun l => by
    have : B.compr₂ l ∈ LinearMap.range Θ := by
      refine mem_of_invariant hnm hπ _ (fun e => h0 ?_) ?_ ?_ _ fun τ u P x => congrArg l (hB τ u P x)
      · refine LinearMap.ext₂ fun P x => ?_
        refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l' => ?_
        have : Θ l' = 0 := by rw [← Submodule.mem_bot ℂ, ← e]; exact ⟨l', rfl⟩
        exact LinearMap.congr_fun₂ this P x
      · rintro _ ⟨l', rfl⟩ τ u P x
        exact congrArg l' (hinv τ u P x)
      · rintro _ ⟨l', rfl⟩ τ g
        exact ⟨l' ∘ₗ ρ τ g, LinearMap.ext₂ fun P x => (congrArg l' (heq τ g P x)).symm⟩
    obtain ⟨l', hl'⟩ := this
    exact ⟨l', fun P x => LinearMap.congr_fun₂ hl' P x⟩
  have hker : LinearMap.ker (TensorProduct.lift It) ≤ LinearMap.ker (TensorProduct.lift B) := fun t ht => by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
    obtain ⟨l', hl'⟩ := key l
    have e : l' ∘ₗ TensorProduct.lift It = l ∘ₗ TensorProduct.lift B := TensorProduct.ext' hl'
    rw [← LinearMap.comp_apply, ← e, LinearMap.comp_apply, LinearMap.mem_ker.1 ht, map_zero]
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    (((LinearMap.ker (TensorProduct.lift It)).liftQ _ hker) ∘ₗ (TensorProduct.lift It).quotKerEquivRange.symm.toLinearMap)
  refine ⟨L, fun P x => ?_⟩
  have := LinearMap.congr_fun hL ⟨_, ⟨P ⊗ₜ[ℂ] x, rfl⟩⟩
  exact this.trans (congrArg ((LinearMap.ker (TensorProduct.lift It)).liftQ _ hker)
    (LinearMap.quotKerEquivRange_symm_apply_image (TensorProduct.lift It) (P ⊗ₜ[ℂ] x) ⟨_, rfl⟩))
end Algebra
end GlobalTheory.DefLift
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefLiftMult
open Matrix
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
theorem mem_multT_of_equivariant : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (π : D.what₂.Tau → Matrix.unitaryGroup (Fin V.rank) ℂ → Module.End ℂ (SmT M)) (J : Set (GA D V)) (χ : GA D V → ℂ) (L : SmT M →ₗ[ℂ] (GA D V → ℂ)), IsInfFam θ → V.SigOK → AllPlus M → (∀ τ, FiniteDimensional ℂ (M.H τ) ∧ M.sm τ = ⊤) → FiniteDimensional ℂ (SmT M) → Function.Injective (inclT M) → IsTensAct M π → (∀ x, IsAutFun V (L x)) → (∀ x, ∀ k ∈ J, ∀ g, L x (g * k) = χ k * L x g) → (∀ τ u x, L (π τ u x) = rTr V (atTau θ V τ (unfr M τ u)) (L x)) → L ∈ MultT θ M J χ := by
  intro D θ V S M π J χ L hθ hs hp hfd hT hinj hπ haut hlev heq
  have hd := isDefinite hs hp
  refine (mem_multT θ M J χ L).2 (Submodule.subset_span ?_)
  have e : ∀ v : M.Vec, PiTensorProduct.lift.symm L v = L (PiTensorProduct.tprod ℂ v) := fun v => rfl
  refine ⟨fun v => ?_, fun v => GlobalTheory.DefiniteEnd.isCuspFun_of_definite hs hd _, fun v k hk g => hlev _ k hk g,
    fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
  · rw [e]
    refine (GlobalTheory.DefiniteForms.autFunDefIffSm D θ hθ V hs hd _).1 ⟨haut _, ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine rTr_mem hθ _ (fun τ g hg => ?_) hk _ (LinearMap.mem_range_self L _)
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := hp.exists_unfr τ hg
    exact ⟨_, heq τ u x⟩
  · obtain ⟨u, rfl⟩ := hp.exists_unfr τ hg
    rw [e, e, ← heq]
    congr 1
    exact hinj ((actT_tprod τ _ v w hw).trans (hπ τ u _).symm)
  · haveI := (hfd τ).1
    exact GlobalTheory.DefiniteEnd.exists_sobCont M τ _ v x
end GlobalTheory.DefLiftMult
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_multT_of_equivariant' : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (π : D.what₂.Tau → Matrix.unitaryGroup (Fin V.rank) ℂ → Module.End ℂ (SmT M)) (J : Set (GA D V)) (χ : GA D V → ℂ) (L : SmT M →ₗ[ℂ] (GA D V → ℂ)), IsInfFam θ → V.SigOK → AllPlus M → (∀ τ, FiniteDimensional ℂ (M.H τ) ∧ M.sm τ = ⊤) → FiniteDimensional ℂ (SmT M) → Function.Injective (inclT M) → IsTensAct M π → (∀ x, IsAutFun V (L x)) → (∀ x, ∀ k ∈ J, ∀ g, L x (g * k) = χ k * L x g) → (∀ τ u x, L (π τ u x) = rTr V (atTau θ V τ (unfr M τ u)) (L x)) → L ∈ MultT θ M J χ := by
  first | exact @GlobalTheory.DefLiftMult.mem_multT_of_equivariant | exact GlobalTheory.DefLiftMult.mem_multT_of_equivariant | (intros; apply GlobalTheory.DefLiftMult.mem_multT_of_equivariant <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.DefLift
section Lift
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
  MeasureTheory GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
theorem ioExists_definite {V W : HSp D} {S S' : D.what₂.Tau → SPar} (M : DSModel V S) (M' : DSModel W S')
    {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f : WO V W → ℂ}
    (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω) (hV : V.SigOK) (hW : W.SigOK) (hrk : V.rank ≤ W.rank)
    (hM : AllPlus M) (hM' : AllPlus M') (hpt : ∀ P, IsThetaFunO ψ V W (ptOf ψ θ M M' f P))
    (hvac : ∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO (cart M τ) (cart M' τ)) f)
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M} (hIt : IsItW θ M M' ω (ptOf ψ θ M M' f) It)
    {J : Set (GA D V)} {χ : GA D V → ℂ} (hJ : ∀ κ ∈ J, κ ∈ GfC V ∧ ω (κ, 1) f = χ κ • f)
    (hU : ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ k ∈ U, k ∈ GfC V → k ∈ J ∧ χ k = 1)
    {ν : Measure (GA D W)} {𝓕 : Set (GA D W)} (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ W) 𝓕 ν)
    {J' : Set (GA D W)} {χ' : GA D W → ℂ} {C : Submodule ℂ (SmT M' →ₗ[ℂ] (GA D W → ℂ))} (hC : C ≤ MultT θ M' J' χ') :
    Lift.IoExists ν 𝓕 (thetaKO ω) (ptOf ψ θ M M' f) It C (MultT θ M J χ) := by
  have hf : IsThetaFunO ψ V W f := by
    have := hpt 1
    rwa [ptOf, GlobalTheory.FiniteFock.pureTensorO_one] at this
  have m1 := GlobalTheory.T.finiteDimensional_smooth_irreducible_of_allPlus D V S M hM
  have m2 := GlobalTheory.T.finiteDimensional_smooth_irreducible_of_allPlus D W S' M' hM'
  obtain ⟨fd, inj, π, hπ, irr⟩ := GlobalTheory.T.tensorProduct_definiteUnitary_localModels_irreducible D V S M m1 hM
  obtain ⟨fd', inj', π', hπ', irr'⟩ := GlobalTheory.T.tensorProduct_definiteUnitary_localModels_irreducible D W S' M' m2 hM'
  have hfock := GlobalTheory.T.definiteUnitary_realPoints_act_fock_substitution D ψ V W χS χT ω θ S S' M M' f hω hθ hV hW hM hM' hf hvac
  choose cV hcV0 hcV using fun τ => (hfock τ).1
  choose cW hcW0 hcW using fun τ => (hfock τ).2
  have hF := fun F : C => GlobalTheory.T.multiplicitySpace_definite_continuous_invariant_equivariant D θ W S' M' π' J' χ' hM' (fun τ => (m2 τ).2.1) inj' hπ' F (hC F.2)
  have hL := fun (F : C) φ v => GlobalTheory.T.definiteThetaIntegral_integrable_continuous D ψ V W χS χT ω ν 𝓕 _ _ hω hM'.posDef hν h𝓕 (hpt φ) (hF F v).1 (hF F v).2.1
  let pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ) := pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f
  have hpe : ∀ P, ptOf ψ θ M M' f P = pt P := fun _ => rfl
  obtain ⟨B, hB⟩ := exists_trilinear ν 𝓕 (fun g h => LinearMap.proj 0 ∘ₗ ω (g, h)) pt C fun F φ v => (hL F φ v).1
  replace hB : ∀ φ v F, B φ v F =
      Lift.liftInt ν 𝓕 (thetaKO ω) (ptOf ψ θ M M' f φ) ((F : SmT M' →ₗ[ℂ] (GA D W → ℂ)) v) := hB

  have hcol : ∀ τ g P x, It (cV τ g • colSub W.rank τ g P) x = π τ g (It P x) := fun τ g P x => inj <| by
    rw [hπ]
    exact hIt.eqK τ _ (hM.unfr_mem τ g) P _ (by rw [hcV, hpe, hpe, map_smul]) x
  have hrow : ∀ τ u P x, It (cW τ u • rowSub V.rank τ u P) (π' τ u x) = It P x := fun τ u P x =>
    hIt.invK τ _ (hM'.unfr_mem τ u) P _ x _ (by rw [hcW, hpe, hpe, map_smul]) (hπ' τ u x)
  have hBrow : ∀ τ u P x, B (cW τ u • rowSub V.rank τ u P) (π' τ u x) = B P x := fun τ u P x =>
    LinearMap.ext fun F => by
      rw [hB, hB, (hF F x).2.2, hpe, map_smul, ← hpe, ← hcW]
      exact GlobalTheory.T.definiteThetaIntegral_invariant_real_translate D ψ V W χS χT ω ν 𝓕 _ _ hω hM'.posDef hν h𝓕 (hpt P) (hF F x).1 (hF F x).2.1 _
        (GlobalTheory.PointAtPlaceHom.atTau_spec hθ W τ (hM'.unfr_mem τ u)).1
  have irr'' : IrrFam fun τ u => cW τ u • π' τ u := fun U h => irr' U fun τ u x hx =>
    (U.smul_mem_iff (hcW0 τ u)).1 (h τ u x hx)
  obtain ⟨L, hLB⟩ := exists_factor hrk irr'' (fun τ g => (cV τ g)⁻¹ • π τ g) It hIt.ne
    (fun τ u P x => by rw [← hrow τ u P x]; simp only [LinearMap.smul_apply, map_smul])
    (fun τ g P x => by
      rw [LinearMap.smul_apply, ← hcol, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (hcV0 τ g), one_smul])
    B (fun τ u P x => by rw [← hBrow τ u P x]; simp only [LinearMap.smul_apply, map_smul])

  have hspan : Submodule.span ℂ {y | ∃ P x, It P x = y} = ⊤ := by
    refine (irr _ fun τ g y hy => ?_).resolve_left fun e => hIt.ne (LinearMap.ext₂ fun P x => ?_)
    · refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (π τ g) _)).2 ?_ hy)
      rintro _ ⟨P, x, rfl⟩
      exact Submodule.subset_span ⟨_, _, hcol τ g P x⟩
    · exact (Submodule.span_eq_bot.1 e) _ ⟨P, x, rfl⟩
  have hind : ∀ p : SmT M → Prop, (∀ P x, p (It P x)) → p 0 → (∀ x y, p x → p y → p (x + y)) → ∀ y, p y := by
    intro p h1 h2 h3 y
    have hy : y ∈ Submodule.span ℂ {y | ∃ P x, It P x = y} := hspan ▸ Submodule.mem_top
    suffices ∀ c : ℂ, p (c • y) by simpa using this 1
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨P, x, rfl⟩ := h; intro c; rw [← map_smul]; exact h1 _ _
    | zero => intro c; rwa [smul_zero]
    | add _ _ _ _ a b => intro c; rw [smul_add]; exact h3 _ _ (a c) (b c)
    | smul a _ _ h => intro c; rw [smul_smul]; exact h _
  have hshift : ∀ (k : GA D V) s F g, Lift.liftInt ν 𝓕 (thetaKO ω) s F (g * k) =
      Lift.liftInt ν 𝓕 (thetaKO ω) (ω (k, 1) s) F g := fun k s F g => by
    unfold Lift.liftInt thetaKO
    congr 1; funext h
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one]
  have hmem : ∀ F : C, L.flip F ∈ MultT θ M J χ := fun F => by
    have hlev : ∀ x, ∀ k ∈ J, ∀ g, L.flip F x (g * k) = χ k * L.flip F x g := by
      refine hind _ (fun P x k hk g => ?_) (fun k _ g => by simp) fun x y a b k hk g => by
        simp only [map_add, Pi.add_apply, a k hk g, b k hk g, mul_add]
      have e : ω (k, 1) (pt P) = χ k • pt P := by
        exact GlobalTheory.FiniteFock.om_pureTensorO_of_finite ψ θ V W χS χT ω hθ hω (cart M) (cart M') (onb M) (onb M') f hpt k (hJ k hk).1 1 (one_mem _) _
          (hJ k hk).2 P
      have e2 : B (χ k • P) x F g = χ k * B P x F g := by rw [map_smul]; rfl
      rw [LinearMap.flip_apply, hLB, ← e2, hB, hB, hshift, hpe, hpe, e, pt.map_smul]
    refine GlobalTheory.T.mem_multT_of_equivariant' D θ V S M π J χ _ hθ hV hM (fun τ => ⟨(m1 τ).1, (m1 τ).2.1⟩) fd inj hπ (fun x => ⟨?_, ?_, ?_⟩) hlev
      fun τ g => ?_
    · revert x
      refine hind _ (fun P x γ hγ g => ?_) (fun γ _ g => by simp) fun x y a b γ hγ g => by
        simp only [map_add, Pi.add_apply, a γ hγ g, b γ hγ g]
      rw [LinearMap.flip_apply, hLB, hB]
      unfold Lift.liftInt
      congr 1; funext h
      rw [← (GlobalTheory.thetaKO_continuous_and_rat_invariant ψ V W χS χT ω hω _ (hpt P)).2 γ hγ 1 (one_mem _) g h, one_mul]
    · obtain ⟨U, hU1, hU2⟩ := hU
      exact ⟨U, hU1, fun k hk hk' g => by rw [hlev x k (hU2 k hk hk').1, (hU2 k hk hk').2, one_mul]⟩
    · revert x
      refine hind _ (fun P x => ?_) (by rw [map_zero]; exact continuous_const) fun x y a b => by
        rw [map_add]; exact a.add b
      rw [LinearMap.flip_apply, hLB, hB]
      exact (hL F P x).2
    · refine hind _ (fun P x => ?_) (by rw [map_zero, map_zero]; rfl) fun x y a b => by
        rw [map_add, map_add, map_add, a, b]; rfl
      funext h
      rw [← hcol, LinearMap.flip_apply, LinearMap.flip_apply, hLB, hLB, hB, hB, rTr, hshift, hcV, hpe, hpe, map_smul]
  exact ⟨L.flip.codRestrict _ hmem, fun F φ v => (hL F φ v).1, fun F φ v g => by
    rw [← hB, ← hLB]; rfl⟩
end Lift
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
  Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam →
    R.IsModels → R.chain_ωX → R.chain_vX → R.chain_ptX → R.chain_ItX →
    ∃ io, ({ R with ioX := io } : RealDat D A Ks).chain_ioX := by
  intro D G _ _ Pl0 T A Ks _ _ _ R hL _ hM hω hv hpt hIt
  have h : IoXSt R := fun t => by
    obtain ⟨J', χ', hC⟩ := GlobalTheory.DefiniteEnd.endForms D G Pl0 T A Ks R hM.inf hM.cX hM.prX hM.HX t
    have hf : IsThetaFunO R.ψ _ _ (R.vX t) := by
      have := hpt t 1
      rwa [RealDat.ptX, GlobalTheory.FiniteFock.pureTensorO_one] at this
    refine ioExists_definite (R.MY (D.R.m - 1)) R.MX hM.inf (hω t) (D.sp.Y_sig _) D.sp.X'_sig ?_
      (allPlus_of_le _ (le_min le_rfl (Nat.sub_le _ _)) _) (allPlus_of_le _ (Nat.sub_le _ _) _) (hpt t)
      (isFockVacAt_stepVec (hv t) hf) (hIt t) (fun κ hκ => ⟨hκ.1, ?_⟩) (GlobalTheory.GoodFiniteDim.exists_open_subgroup _ _ _)
      (hM.νX t).1.1 (hM.νX t).2 hC
    · rw [D.sp.Y_rank _ (min_le_right _ _), D.sp.X'_rank]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _
    · exact SourceLaw.law_of_pair (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv) R.βX (R.datXt t)
        (GlobalTheory.T.lastVector_lift_pair_flagLevel_characters R hL hM.inf hω hv t 1 κ 1 (SourceLaw.isLift_of_mem _ _ (R.datYt t (D.R.m - 1) R.triv) hκ)
          (SourceLaw.isLift_one _ _ (R.datXt t)))
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩
