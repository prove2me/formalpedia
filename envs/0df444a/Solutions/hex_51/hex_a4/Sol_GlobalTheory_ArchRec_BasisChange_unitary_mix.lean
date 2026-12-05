-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.unitary_mix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:17:02.624732+00:00
-- url     : https://prove2.me/submissions/46b02970-103e-4a74-b967-00c6b1d8702f

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution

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
theorem solution {N : Matrix σ σ ℂ} (h : N * Nᴴ = 1) (e e' : σ → Bool) (he : ∀ w v, N w v ≠ 0 → e w = e' v) :
    (Matrix.of fun w v => if e w then N w v else star (N w v)) *
      (Matrix.of fun w v => if e w then N w v else star (N w v))ᴴ = 1 := by
  ext w w'
  have hww := congrFun (congrFun h w) w'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply] at hww ⊢
  by_cases hw : e w = e w'
  · cases hb : e w with
    | true =>
      have hb' : e w' = true := by rw [← hw]; exact hb
      simp only [hb', if_true]
      exact hww
    | false =>
      have hb' : e w' = false := by rw [← hw]; exact hb
      simp only [hb', Bool.false_eq_true, if_false, star_star]
      have hs := congrArg star hww
      rw [star_sum] at hs
      simp only [star_mul', star_star] at hs
      rw [hs]
      split_ifs <;> simp
  · have hne : w ≠ w' := fun hh => hw (by rw [hh])
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : N w v = 0
    · simp [h1]
    · have h3 : N w' v = 0 := by
        by_contra h3
        exact hw ((he w v h1).trans (he w' v h3).symm)
      simp [h3]
