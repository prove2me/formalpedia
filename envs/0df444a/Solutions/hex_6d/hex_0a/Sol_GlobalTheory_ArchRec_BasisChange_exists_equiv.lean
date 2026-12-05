-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:42.195226+00:00
-- url     : https://prove2.me/submissions/2fee16f5-df9b-4cf1-bf51-c17e7afd10da

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_7b.hex_b4.Thm_GlobalTheory_ArchRec_BasisChange_fockIp_eq
import Theorems.hex_72.hex_7a.Thm_GlobalTheory_ArchRec_BasisChange_lsub_homog
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_JointHarm_FMul_fockL_lsub_adj
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_JointHarm_FMul_lsub_mul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_JointHarm_FMul_lsub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.BasisChange
open GlobalTheory.JointHarm.FMul (lsub lsub_X lsub_one lsub_mul fockL_lsub_adj Jm_mul_Jm Jm_conj)
open scoped Kronecker ComplexOrder
variable {σ : Type}
variable [Fintype σ]
variable [DecidableEq σ]
theorem solution {M : Matrix σ σ ℂ} (h : M * Mᴴ = 1) :
    ∃ ς : MvPolynomial σ ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ, Graded ς ∧ (∀ P Q, fockIp (ς P) (ς Q) = fockIp P Q) ∧
      ∀ P, ς P = lsub M P := by
  have h' : Mᴴ * M = 1 := mul_eq_one_comm.mp h
  have back : ∀ P, lsub M (lsub Mᴴ P) = P := fun P => by
    rw [← AlgHom.comp_apply, ← lsub_mul, h, lsub_one]; rfl
  have forth : ∀ P, lsub Mᴴ (lsub M P) = P := fun P => by
    rw [← AlgHom.comp_apply, ← lsub_mul, h', lsub_one]; rfl
  refine ⟨{ (lsub M).toLinearMap with invFun := lsub Mᴴ, left_inv := forth, right_inv := back }, ?_, ?_,
    fun P => rfl⟩
  · intro d P
    change (lsub M P).IsHomogeneous d ↔ P.IsHomogeneous d
    refine ⟨fun hP => ?_, fun hP => lsub_homog M hP⟩
    simpa only [forth] using lsub_homog Mᴴ hP
  · intro P Q
    change fockIp (lsub M P) (lsub M Q) = fockIp P Q
    rw [fockIp_eq, fockIp_eq, fockL_lsub_adj, forth]
