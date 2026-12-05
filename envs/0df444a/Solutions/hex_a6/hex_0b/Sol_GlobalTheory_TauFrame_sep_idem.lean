-- Prove2me | solution 1 for GlobalTheory.TauFrame.sep_idem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:13.482035+00:00
-- url     : https://prove2.me/submissions/772fcf01-dabb-4934-a520-3135f8db8676

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfFullLattice
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamTensorCoordinatesOfBasis
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmulMemFilV
import Definitions.hex_1f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralFactorOfIdempotentSubfield
import Definitions.hex_c2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAutLeOneIff
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
theorem solution {F K C R : Type} [Field F] [Field K] [Algebra F K] [CommRing C] [Ring R]
    [Algebra F C] [Algebra C R] [Algebra F R] [IsScalarTower F C R] (B : K →ₐ[F] R) (j : K →ₐ[F] C)
    {n : ℕ} (α β : Fin n → K)
    (h1 : ∀ κ : K, ∑ i, (κ * α i) ⊗ₜ[F] β i = ∑ i, α i ⊗ₜ[F] (κ * β i)) (h2 : ∑ i, α i * β i = 1) :
    (∑ i, j (β i) • B (α i)) * (∑ i, j (β i) • B (α i)) = ∑ i, j (β i) • B (α i) := by
  set E := ∑ i, j (β i) • B (α i) with hE
  let φ : K ⊗[F] K →ₗ[F] R := TensorProduct.lift (LinearMap.mk₂ F (fun a c => j c • B a)
    (fun a a' c => by simp [smul_add]) (fun r a c => by rw [map_smul, smul_comm])
    (fun a c c' => by simp [add_smul]) (fun r a c => by rw [map_smul, smul_assoc]))
  have hφ : ∀ a c, φ (a ⊗ₜ c) = j c • B a := fun a c => rfl
  have key : ∀ κ, B κ * E = j κ • E := by
    intro κ
    have := congrArg φ (h1 κ)
    simp only [map_sum, hφ, map_mul] at this
    rw [hE, Finset.mul_sum, Finset.smul_sum]
    simp only [mul_smul_comm, smul_smul]
    exact this
  calc E * E = ∑ i, j (β i) • (B (α i) * E) := by
        conv_lhs => rw [hE, Finset.sum_mul]
        simp only [smul_mul_assoc, hE]
    _ = j (∑ i, α i * β i) • E := by
        simp only [key, smul_smul, map_sum, map_mul, Finset.sum_smul, mul_comm]
    _ = E := by rw [h2, map_one, one_smul]
