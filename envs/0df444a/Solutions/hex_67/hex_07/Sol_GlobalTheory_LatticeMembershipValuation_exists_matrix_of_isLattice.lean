-- Prove2me | solution 1 for GlobalTheory.LatticeMembershipValuation.exists_matrix_of_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:25:51.727214+00:00
-- url     : https://prove2.me/submissions/cd2d217d-1bf9-460d-86d9-d8ae24490e71

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnMemLatticeIffIdeal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_fb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMatrixOfIsLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d5.hex_9d.Thm_GlobalTheory_SplitLatBasis_exists_matrix_of_isLattice
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.LatticeMembershipValuation
open GlobalTheory.FinPl (SplitPt Frame)
open GlobalTheory.SeeSaw (idV FI)

theorem solution {O K : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {n : ℕ} (Λ : Submodule O (Fin n → K)) (hΛ : Λ.IsLattice K) :
    ∃ b : Matrix (Fin n) (Fin n) K, Function.Injective b.mulVec ∧
      ∀ x : Fin n → K, (∀ i, x i ∈ (1 : Submodule O K)) ↔ b *ᵥ x ∈ Λ := by
  have : Module.Free O Λ := Submodule.IsLattice.free K Λ
  have hr : Module.finrank O Λ = n := by
    rw [Submodule.IsLattice.finrank_of_pi K Λ, Fintype.card_fin]
  let bO : Module.Basis (Fin n) O Λ := Module.finBasisOfFinrankEq O Λ hr
  let bK : Module.Basis (Fin n) K (Fin n → K) := bO.extendOfIsLattice K
  have hbK : ∀ j, bK j = (bO j : Fin n → K) := fun j => Module.Basis.extendOfIsLattice_apply K bO j
  have hmv : ∀ x : Fin n → K,
      (LinearMap.toMatrix' (bK.equivFun.symm : (Fin n → K) →ₗ[K] (Fin n → K))) *ᵥ x
        = ∑ j, x j • (bO j : Fin n → K) := by
    intro x
    rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hbK]
  refine ⟨LinearMap.toMatrix' (bK.equivFun.symm : (Fin n → K) →ₗ[K] (Fin n → K)), ?_, ?_⟩
  · intro x y hxy
    have h1 : (LinearMap.toMatrix' (bK.equivFun.symm : (Fin n → K) →ₗ[K] (Fin n → K))) *ᵥ x
        = (LinearMap.toMatrix' (bK.equivFun.symm : (Fin n → K) →ₗ[K] (Fin n → K))) *ᵥ y := hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h1
    exact bK.equivFun.symm.injective h1
  · intro x
    rw [hmv]
    constructor
    · intro hx
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hx j)
      rw [← ho, algebraMap_smul]
      exact Λ.smul_mem o (bO j).2
    · intro hmem i
      have hy : (∑ j, x j • (bO j : Fin n → K))
          = ∑ j, (algebraMap O K (bO.repr ⟨_, hmem⟩ j)) • (bO j : Fin n → K) := by
        have h2 := congrArg Subtype.val (bO.sum_repr ⟨_, hmem⟩)
        rw [Submodule.coe_sum] at h2
        refine Eq.trans h2.symm (Finset.sum_congr rfl fun j _ => ?_)
        rw [Submodule.coe_smul, algebraMap_smul]
      have hx : x = fun j => algebraMap O K (bO.repr ⟨_, hmem⟩ j) := by
        apply bK.equivFun.symm.injective
        rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
        simp only [hbK]
        exact hy
      rw [hx]
      exact Submodule.mem_one.2 ⟨_, rfl⟩
