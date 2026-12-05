-- Prove2me | solution 1 for GlobalTheory.ArchRec.Lift.star_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:21.910409+00:00
-- url     : https://prove2.me/submissions/330fec2d-6474-4c0b-ae35-533ad30280b9

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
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
noncomputable section
namespace GlobalTheory.ArchRec.Lift
private theorem portHelperc749a1b8426a {p q : ℕ} {Z : Mat p q} (hZ : Z ∈ upq p q) : conj Z.trace = -Z.trace := by
  have hJ : Jm p q * Jm p q = 1 := by
    simp [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_multiply]
  have h : Zᴴ * Jm p q + Jm p q * Z = 0 := hZ
  have h2 := congrArg (fun X => Matrix.trace (X * Jm p q)) h
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.zero_mul, Matrix.trace_zero] at h2
  rw [Matrix.mul_assoc, hJ, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
    Matrix.trace_conjTranspose] at h2
  exact eq_neg_of_add_eq_zero_left h2
end GlobalTheory.ArchRec.Lift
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
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Lift

theorem solution {p q : ℕ} {Z : Mat p q} (hZ : Z ∈ upq p q) (c : ℚ) :
    conj ((c : ℂ) * Z.trace) = -((c : ℂ) * Z.trace) := by
  rw [map_mul, GlobalTheory.ArchRec.Lift.portHelperc749a1b8426a hZ, map_ratCast, mul_neg]
