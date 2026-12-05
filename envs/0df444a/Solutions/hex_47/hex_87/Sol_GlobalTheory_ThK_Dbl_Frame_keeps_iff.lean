-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Frame.keeps_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:00.548352+00:00
-- url     : https://prove2.me/submissions/a2d00e0a-f7f7-4b73-97fc-5f558dd6efea

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectors
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_26.hex_bf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_GramInvSmul
import Definitions.hex_da.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IncMInvmul
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Mathlib
import Definitions.hex_f0.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameB
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Definitions.hex_67.hex_cb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Hypotheses2
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_AdelicU_mem_latHat_iff
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_ThK_Dbl_Frame_comp_eF
import Theorems.hex_d8.hex_53.Thm_GlobalTheory_ThK_Dbl_Frame_eF_sq
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_ThK_Dbl_Frame_smul_incl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
private theorem portHelper23af0732036a {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)} {a : Fv F v}
    (ha : a ∈ v.adicCompletionIntegers F) {x : Fin n → E} (hx : x ∈ L) :
    (fun i => a ⊗ₜ[F] x i) ∈ latLoc F L v := AddSubgroup.subset_closure ⟨a, ha, x, hx, rfl⟩
end Lattice
end GlobalTheory.AdelicU
end
end


section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open Formalism.UG (bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
private theorem portHelper119a0116a2f9 (hL : Y.L.FG) (z : Fin n → AE F E) :
    z ∈ latHat Y ↔ eF F • z = z ∧ ∀ v, compFin F E v ∘ z ∈ latLoc F Y.L v := by
  constructor
  · intro hz
    induction hz using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, ha', x, hx, rfl⟩ := hy
      refine ⟨?_, fun v => ?_⟩
      · have : a.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 ha
        rw [smul_smul]
        congr 1
        exact Prod.ext ((zero_mul _).trans this.symm) (one_mul _)
      · convert GlobalTheory.AdelicU.portHelper23af0732036a (ha' v) hx using 1
        exact funext fun i => congrArg (compFin F E v) (smul_incl a (x i))
    | zero => exact ⟨smul_zero _, fun v => by
        convert zero_mem (latLoc F Y.L v) using 1
        exact funext fun i => map_zero _⟩
    | add y z _ _ hy hz => exact ⟨by rw [smul_add, hy.1, hz.1], fun v => by
        convert add_mem (hy.2 v) (hz.2 v) using 1
        exact funext fun i => map_add _ _ _⟩
    | neg y _ hy => exact ⟨by rw [smul_neg, hy.1], fun v => by
        convert neg_mem (hy.2 v) using 1
        exact funext fun i => map_neg _ _⟩
  · rintro ⟨h1, h2⟩
    let π := Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)
    let ι : Af F ⊗[F] E →ₗ[F] AE F E := TensorProduct.map (LinearMap.inr F (Ainf F) (Af F)) LinearMap.id
    have e1 : ∀ y, ι (π y) = eF F • y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | tmul a x => exact congrArg (· ⊗ₜ[F] x) (Prod.ext (zero_mul _).symm (one_mul _).symm)
    have e2 : ∀ v y, Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) (π y) = compFin F E v y := fun v y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a x => rfl
    have e3 : ∀ y ∈ Formalism.MainNotions.StandardLattice.latHat F E (Y.L : Set (Fin n → E)), ι ∘ y ∈ latHat Y := fun y hy => by
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, ha, x, hx, rfl⟩ := hy
        exact AddSubgroup.subset_closure ⟨LinearMap.inr F (Ainf F) (Af F) a, map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F),
          ha, x, hx, funext fun i => (smul_incl _ _).symm⟩
      | zero =>
        convert zero_mem (latHat Y) using 1
        exact funext fun i => map_zero _
      | add y z _ _ hy hz =>
        convert add_mem hy hz using 1
        exact funext fun i => map_add _ _ _
      | neg y _ hy =>
        convert neg_mem hy using 1
        exact funext fun i => map_neg _ _
    convert e3 (π ∘ z) ((mem_latHat_iff hL _).2 fun v => by
      convert h2 v using 1
      exact funext fun i => e2 v _) using 1
    exact funext fun i => (congrFun h1 i).symm.trans (e1 _).symm
end GlobalTheory.ThK.Dbl.Frame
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open Formalism.UG (bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem solution (hL : Y.L.FG) {a : GL (Fin n) (AE F E)} (ha : IsLatticeFrame Y.L a) (x : G2 σ Y) :
    Keeps x ↔ ∀ v, Int (intLoc F E v) (bc (compFin F E v) ((two a)⁻¹ * x.1 * two a)).1 := by
  let P : (Fin n ⊕ Fin n → AE F E) → Prop := fun u => eF F • u = u ∧ ∀ v i, compFin F E v ((((two a)⁻¹).1 *ᵥ u) i) ∈ intLoc F E v
  have h1 : ∀ z, z ∈ latHat Y ↔ eF F • z = z ∧ ∀ v i, compFin F E v (((a⁻¹).1 *ᵥ z) i) ∈ intLoc F E v := fun z =>
    (GlobalTheory.ThK.Dbl.Frame.portHelper119a0116a2f9 hL z).trans (and_congr_right' (forall_congr' fun v => Iff.symm ((ha v _).trans (iff_of_eq (congrArg (· ∈ _) (funext fun i =>
      (RingHom.map_mulVec _ _ _ i).symm.trans (by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]; rfl)))))))
  have h2 : ∀ u : Fin n ⊕ Fin n → AE F E, u ∘ Sum.inl ∈ latHat Y ∧ u ∘ Sum.inr ∈ latHat Y ↔ P u := fun u => by
    have e : ((two a)⁻¹).1 *ᵥ u = Sum.elim ((a⁻¹).1 *ᵥ (u ∘ Sum.inl)) ((a⁻¹).1 *ᵥ (u ∘ Sum.inr)) := by
      change Matrix.fromBlocks _ _ _ _ *ᵥ u = _
      rw [Matrix.fromBlocks_mulVec]; simp
    simp only [h1, P, e, funext_iff, Sum.forall, forall_and, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Function.comp_apply]
    tauto
  have h3 : Keeps x ↔ ∀ u, P u → P (mat2 x *ᵥ u) :=
    ⟨fun h u hu => (h2 _).1 (by simpa only [Sum.elim_comp_inl_inr] using h _ _ ((h2 u).2 hu).1 ((h2 u).2 hu).2),
      fun h z z' hz hz' => (h2 _).2 (h _ ((h2 (Sum.elim z z')).1 ⟨hz, hz'⟩))⟩
  rw [h3]
  constructor
  · intro h v i j
    have := (h (eF F • (two a).1 *ᵥ Pi.single j 1) ⟨by rw [smul_smul, eF_sq], fun v i => ?_⟩).2 v i
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, comp_eF, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_single_one] at this
      exact this
    · rw [Matrix.mulVec_smul, Pi.smul_apply, comp_eF, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.single_apply]
      split_ifs
      · rw [map_one]; exact one_mem _
      · rw [map_zero]; exact zero_mem _
  · refine fun h u hu => ⟨by rw [← Matrix.mulVec_smul, hu.1], fun v i => ?_⟩
    have e : ((two a)⁻¹).1 *ᵥ mat2 x *ᵥ u = ((two a)⁻¹ * x.1 * two a).1 *ᵥ ((two a)⁻¹).1 *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul _ (two a)⁻¹, mul_inv_cancel_right]; rfl
    rw [e, RingHom.map_mulVec]
    rw [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun j _ => mul_mem (h v i j) (hu.2 v j)
