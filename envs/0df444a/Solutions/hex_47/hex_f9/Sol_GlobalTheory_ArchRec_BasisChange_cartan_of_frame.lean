-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.cartan_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:37.345773+00:00
-- url     : https://prove2.me/submissions/aa313da7-6323-44b5-bff1-6e717e2392f0

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_JointHarm_FMul_Jm_conj
import Theorems.hex_a9.hex_dc.Thm_GlobalTheory_JointHarm_FMul_Jm_mul_Jm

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
variable {m n : ℕ}
theorem solution {G s fr : Mn n} {ε : Fin n → Bool} (h : IsFrameOf G s ε fr) : IsCartanInv G s := by
  obtain ⟨hu, hG, hs⟩ := h
  have hd : IsUnit fr.det := (Matrix.isUnit_iff_isUnit_det fr).mp hu
  have hJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Jm_mul_Jm ε
  have hi : fr * fr⁻¹ = 1 := Matrix.mul_nonsing_inv fr hd
  have hi' : fr⁻¹ * fr = 1 := Matrix.nonsing_inv_mul fr hd
  have hGs : G * s = frᴴ * fr := by
    rw [← hG, hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc fr fr⁻¹, hi, Matrix.one_mul, ← Matrix.mul_assoc (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε), hJ,
      Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc fr fr⁻¹, hi, Matrix.one_mul, ← Matrix.mul_assoc (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε), hJ,
      Matrix.one_mul, hi']
  · have hc : (fr⁻¹)ᴴ * frᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
    rw [Matrix.mul_assoc, hGs, hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Jm_conj, ← hG]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fr⁻¹)ᴴ frᴴ, hc, Matrix.one_mul]
  · rw [hGs]
    simpa using (Matrix.PosDef.one (n := Fin n) (R := ℂ)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hu)
