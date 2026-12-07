-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.RadInt.phi_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:16.68639+00:00
-- url     : https://prove2.me/submissions/d71f9c4e-c00f-438b-80b8-cf7373b2423e

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_1b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormal
import Definitions.hex_17.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosed
import Definitions.hex_6f.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinear
import Definitions.hex_c2.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentConjugationMeasureInvariant
import Definitions.hex_03.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellFunctionCompactSupportUnipotentStatement
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_79.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupOfFinset
import Definitions.hex_53.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetIntegralVolume
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.RadInt
open MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {h N : ℕ} {d : Fin h → ℕ} {hd : ∑ a, d a = N}
variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Levi k fun a => Fin (d a)) W}
variable [MeasurableSpace (unipU k d hd)] [BorelSpace (unipU k d hd)]
namespace GlobalTheory.CompanionTheory.Rodier.RadInt
theorem _root_.solution (ψ : AddChar k Circle) (f f' : IndSp (stdBlocks d hd) ρ) (u₀ : unipU k d hd)
    (hf' : f' = parInd (stdBlocks d hd) ρ u₀.1 f) :
    phi ψ f' = fun x => (((thetaU ψ u₀ : ℂˣ) : ℂ) • LinearMap.id : W →ₗ[ℂ] W) (phi ψ f (x * u₀)) := by
  subst hf'
  funext x
  have e : ((thetaU ψ x)⁻¹ : ℂˣ) = thetaU ψ u₀ * (thetaU ψ (x * u₀))⁻¹ := by
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel, mul_one]
  have e2 : (parInd (stdBlocks d hd) ρ u₀.1 f).1.1 (pm k (wOpen d hd) * x.1) =
      f.1.1 (pm k (wOpen d hd) * (x * u₀).1) := by
    rw [parInd_apply, Subgroup.coe_mul, mul_assoc]
  show (((thetaU ψ x)⁻¹ : ℂˣ) : ℂ) • (parInd (stdBlocks d hd) ρ u₀.1 f).1.1 (pm k (wOpen d hd) * x.1) =
    ((thetaU ψ u₀ : ℂˣ) : ℂ) • ((((thetaU ψ (x * u₀))⁻¹ : ℂˣ) : ℂ) • f.1.1 (pm k (wOpen d hd) * (x * u₀).1))
  rw [e, e2, Units.val_mul, mul_smul]
end GlobalTheory.CompanionTheory.Rodier.RadInt
