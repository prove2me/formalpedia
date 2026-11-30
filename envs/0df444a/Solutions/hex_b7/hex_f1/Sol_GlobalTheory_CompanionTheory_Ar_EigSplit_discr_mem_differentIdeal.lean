-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigSplit.discr_mem_differentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:48.720804+00:00
-- url     : https://prove2.me/submissions/e881b0a8-d91c-4399-ae9d-84ca438b7331

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.EigSplit
theorem _root_.solution : (((discr F : ℤ) : 𝓞 F)) ∈ differentIdeal ℤ (𝓞 F) := by
  have h := Ideal.absNorm_mem (differentIdeal ℤ (𝓞 F))
  rw [NumberField.absNorm_differentIdeal F (𝓞 F)] at h
  rcases Int.natAbs_eq (discr F) with h' | h'
  · have : ((discr F : ℤ) : 𝓞 F) = (((discr F).natAbs : ℕ) : 𝓞 F) := by
      conv_lhs => rw [h']
      simp
    rw [this]; exact h
  · have : ((discr F : ℤ) : 𝓞 F) = -(((discr F).natAbs : ℕ) : 𝓞 F) := by
      conv_lhs => rw [h']
      simp
    rw [this]; exact neg_mem h
end GlobalTheory.CompanionTheory.Ar.EigSplit
