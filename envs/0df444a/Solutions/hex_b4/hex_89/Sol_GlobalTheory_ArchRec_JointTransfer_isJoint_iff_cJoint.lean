-- Prove2me | solution 1 for GlobalTheory.ArchRec.JointTransfer.isJoint_iff_cJoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:32.770713+00:00
-- url     : https://prove2.me/submissions/0c9be0b3-9563-4683-be4b-ebd4cf03dc4f

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
import Theorems.hex_97.hex_81.Thm_GlobalTheory_ArchRec_JointTransfer_isHarm_iff
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ArchRec_JointTransfer_isHi_iff
import Theorems.hex_b4.hex_ce.Thm_GlobalTheory_ArchRec_JointTransfer_isLo_iff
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
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (W : HSp D) (S' : D.what₂.Tau → SPar) (N : DSModel W S') (τ : D.what₂.Tau) (ι σ Z : Type) (A : Mn V.rank → (Z → ℂ) → (Z → ℂ)) (B : Mn W.rank → (Z → ℂ) → (Z → ℂ)) (pt : MvPolynomial ι ℂ → (Z → ℂ)) (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ) (p q r s : ℕ) (T₁ : GrpData p q) (T₂ : GrpData r s) (R₁ : DSRep T₁) (R₂ : DSRep T₂) (a₁ : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)) (a₂ : Mat r s →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)) (l₁ : Ix p q → ℚ) (l₂ : Ix r s → ℚ) (c₁ c₂ : ℚ) (b₁ b₂ : Bool) (e₁ : Ix p q ≃ Fin V.rank) (e₂ : Ix r s ≃ Fin W.rank) (u₁ : kfin M τ → R₁.HK.V) (u₂ : kfin N τ → R₂.HK.V), KTie R₁ M τ l₁ c₁ b₁ true e₁ u₁ → KTie R₂ N τ l₂ c₂ b₂ false e₂ u₂ → Side A pt κ (phiFr (M.fr τ) b₁ e₁) c₁ a₁ → Side B pt κ (phiFr (N.fr τ) b₂ e₂) c₂ a₂ → Graded κ → ∀ Φ, IsJoint M τ A pt N B Φ ↔ CJoint a₁ a₂ (blattner l₁) (blattner l₂) (κ Φ) := by
  intro D V S M W S' N τ ι σ Z A B pt κ p q r s T₁ T₂ R₁ R₂ a₁ a₂ l₁ l₂ c₁ c₂ b₁ b₂ e₁ e₂ u₁ u₂ h₁ h₂ hA hB hκ Φ
  simp only [IsJoint, CJoint, IsHW, isHarm_iff h₁.ord.1 h₁.lie hA hκ, isHarm_iff h₂.ord.1 h₂.lie hB hκ,
    isLo_iff h₁.par h₁.ord hA, isHi_iff h₂.par h₂.ord hB, ne_eq, EmbeddingLike.map_eq_zero_iff]
  constructor
  · rintro ⟨h0, ⟨d, ⟨x1, x2⟩, -, x3⟩, y1, y2⟩
    exact ⟨⟨d, x1, x2, x3⟩, ⟨h0, y1⟩, h0, y2⟩
  · rintro ⟨⟨d, x1, x2, x3⟩, ⟨h0, y1⟩, -, y2⟩
    exact ⟨h0, ⟨d, ⟨x1, x2⟩, x1, x3⟩, y1, y2⟩
