-- Prove2me | solution 1 for GlobalTheory.ArchRec.SignedRename.exists_isPolyIso_graded_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:41.62212+00:00
-- url     : https://prove2.me/submissions/8e9438ec-d687-452c-870b-5ca5f8673df8

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPair
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoGradedIsometry
import Theorems.hex_f6.hex_df.Thm_GlobalTheory_ArchRec_SignedRename_fockIp_ren
import Theorems.hex_ff.hex_ff.Thm_GlobalTheory_ArchRec_SignedRename_isHomogeneous_ren
import Theorems.hex_f6.hex_bf.Thm_GlobalTheory_Chain_RealIt_PolyIso_fwd_locS
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_Chain_RealIt_PolyIso_fwd_locT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SignedRename
open MvPolynomial
open GlobalTheory.Chain.RealIt.PolyIso
theorem solution : ∀ (p q r s a b : ℕ) (ε : Fin a → Bool) (ε' : Fin b → Bool) (e : Ix p q ≃ Fin a) (e' : Ix r s ≃ Fin b), SignCompat ε e → SignCompat ε' e' → ∃ κ : LPol b a ≃ₗ[ℂ] Pol p q r s, IsPolyIso ε ε' e e' κ ∧ Graded κ ∧ ∀ P Q, fockIp (κ P) (κ Q) = fockIp P Q := by
  intro p q r s a b ε ε' e e' h h'
  refine ⟨(kap ε e e').toLinearEquiv, ⟨fun Z P => fwd_locS h h' Z P, fun Z P => fwd_locT h h' Z P⟩, ?_, ?_⟩
  · intro d P
    constructor
    · intro hP
      have hb : bwd ε e e' ((kap ε e e').toLinearEquiv P) = P := (kap ε e e').symm_apply_apply P
      rw [← hb]
      exact isHomogeneous_ren (fun l : Ix p q × Ix r s => (e' l.2, e l.1))
        (fun l => GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn (ε (e l.1))) d _ hP
    · intro hP
      exact isHomogeneous_ren (fun v : Fin b × Fin a => (e.symm v.2, e'.symm v.1))
        (fun v => GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn (ε v.2)) d P hP
  · intro P Q
    let τ : Fin b × Fin a ≃ Ix p q × Ix r s := (Equiv.prodComm _ _).trans (Equiv.prodCongr e.symm e'.symm)
    have hs : ∀ v : Fin b × Fin a, GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn (ε v.2) * conj (GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn (ε v.2)) = 1 := by
      intro v
      unfold GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn
      split <;> simp
    exact fockIp_ren τ (fun v => GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.sgn (ε v.2)) hs P Q
