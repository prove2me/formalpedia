-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BB.isometry_map_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T13:10:50.973805+00:00
-- url     : https://prove2.me/submissions/f901ddfd-fd89-4fc9-a41e-219ff761c2ed

import Mathlib
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_fa.hex_ba.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceFormInvarianceUnderUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.BB
theorem _root_.solution {ι R S K : Type} [Fintype ι] [CommRing R] [CommRing S] [CommRing K]
    (φ : R →+* S) (α : K →+* R) (ψ : K →+* S) (hφ : ∀ x, φ (α x) = ψ x)
    (A : Matrix ι ι R) (B : Matrix ι ι K)
    (h : Aᵀ * B.map α * A = B.map α) :
    (A.map φ)ᵀ * B.map ψ * A.map φ = B.map ψ := by
  have hB : B.map ψ = (B.map α).map φ := by
    ext i j
    simp [hφ]
  have := congrArg (fun X => X.map φ) h
  simp only [Matrix.map_mul] at this
  rw [hB, ← Matrix.transpose_map]
  simpa using this
end GlobalTheory.CompanionTheory.SW.BB
