-- Prove2me | solution 1 for GlobalTheory.ArchRec.SideAt.phiFr_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:36.525834+00:00
-- url     : https://prove2.me/submissions/861dcffc-c8a0-4b3a-a92d-3518ce38377a

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomials
import Theorems.hex_ed.hex_71.Thm_GlobalTheory_ArchRec_SideAt_phi_mem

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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SideAt
theorem solution {p q n : ℕ} {G s fr : Mn n} {ε : Fin n → Bool} (hf : IsFrameOf G s ε fr) {e : Ix p q ≃ Fin n}
    (h : SignCompat ε e) (br : Bool) {Y : Mat p q} (hY : Y ∈ upq p q) :
    (phiFr fr br e Y)ᴴ * G + G * phiFr fr br e Y = 0 := by
  obtain ⟨hu, hG, -⟩ := hf
  have hd : IsUnit fr.det := (Matrix.isUnit_iff_isUnit_det fr).mp hu
  have hX := phi_mem h br hY
  unfold phiFr
  rw [← hG]
  have h1 : (fr⁻¹)ᴴ * frᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hd, Matrix.conjTranspose_one]
  have h2 : fr * fr⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  calc (fr⁻¹ * phi br e Y * fr)ᴴ * (frᴴ * Formalism.REAL.Jm ε * fr) + frᴴ * Formalism.REAL.Jm ε * fr * (fr⁻¹ * phi br e Y * fr)
      = frᴴ * ((phi br e Y)ᴴ * ((fr⁻¹)ᴴ * frᴴ) * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (fr * fr⁻¹) * phi br e Y) * fr := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one, hX, Matrix.mul_zero, Matrix.zero_mul]
