-- Prove2me | solution 1 for GlobalTheory.ArchRec.JointTransfer.killedBy_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:38.621792+00:00
-- url     : https://prove2.me/submissions/cf00df80-93c3-4666-9469-72901317b13a

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
import Theorems.hex_76.hex_96.Thm_GlobalTheory_ArchRec_JointTransfer_phi_skew
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_ArchRec_JointTransfer_phi_symm
import Theorems.hex_e3.hex_83.Thm_GlobalTheory_ArchRec_JointTransfer_skew_mem_upq
import Theorems.hex_36.hex_07.Thm_GlobalTheory_ArchRec_JointTransfer_symm_mem_upq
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.JointTransfer
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {ι σ Z : Type}
  {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  {κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ} {p q : ℕ} {a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
  {c : ℚ} {br : Bool} {e : Ix p q ≃ Fin V.rank}
theorem solution (hA : Side A pt κ (phiFr (M.fr τ) br e) c a) {i j : Ix p q} (hij : i ≠ j)
    (h : i.isLeft = j.isLeft) (P : MvPolynomial ι ℂ) :
    KilledBy M τ A pt (e i) (e j) P ↔ a (if br then Eab j i else Eab i j) (κ P) = 0 := by
  have t1 : (Eab i j - Eab j i).trace = 0 := by
    simp [Eab, Matrix.trace_sub, Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.trace_single_eq_of_ne _ _ _ hij.symm]
  have t2 : (((sb br : ℂ) * Complex.I) • (Eab i j + Eab j i)).trace = 0 := by
    simp [Eab, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.trace_single_eq_of_ne _ _ _ hij.symm]
  have d1 := hA.der _ (skew_mem_upq h) P
  have d2 := hA.der _ (symm_mem_upq h (sb br)) P
  rw [t1, phiFr, phi_skew] at d1
  rw [t2, phiFr, phi_symm] at d2
  have key : a (Eab i j - Eab j i) (κ P) = Complex.I • a (((sb br : ℂ) * Complex.I) • (Eab i j + Eab j i)) (κ P) ↔
      a (if br then Eab j i else Eab i j) (κ P) = 0 := by
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_smul]
    have hI : Complex.I * ((sb br : ℂ) * Complex.I) = -(sb br : ℂ) := by
      linear_combination (sb br : ℂ) * Complex.I_mul_I
    rw [hI]
    have h2 : ∀ v : MvPolynomial σ ℂ, v + v = 0 → v = 0 := fun v hv => by
      rw [← two_smul ℂ v] at hv
      simpa using hv
    cases br
    · simp only [sb, Bool.false_eq_true, if_false, Complex.ofReal_one, neg_smul, one_smul]
      exact ⟨fun hv => h2 _ (by linear_combination hv), fun hv => by rw [hv]; ring⟩
    · simp only [sb, if_true, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_smul]
      exact ⟨fun hv => h2 _ (by linear_combination -hv), fun hv => by rw [hv]; ring⟩
  simp only [mul_zero, zero_smul, add_zero] at d1 d2
  rw [← key]
  constructor
  · rintro ⟨PX, PY, h1, h2, h3⟩
    rw [← (d1 PX).1 h1, ← (d2 PY).1 h2, h3, map_smul]
  · intro hk
    refine ⟨κ.symm _, κ.symm _, (d1 _).2 (κ.apply_symm_apply _), (d2 _).2 (κ.apply_symm_apply _), ?_⟩
    rw [hk, map_smul]
