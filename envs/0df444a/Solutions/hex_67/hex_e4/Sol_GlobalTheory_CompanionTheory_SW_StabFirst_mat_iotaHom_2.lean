-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SW.StabFirst.mat_iotaHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:22.742093+00:00
-- url     : https://prove2.me/submissions/7e1e5176-9efb-4f30-af16-6a4221cc1b11

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_ca.hex_23.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_BlockOneRightInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.StabFirst
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (s : E)
theorem solution (u : HA R σ J) :
    HA.mat R σ _ (iotaHom R σ J s u) = blockGL (HA.mat R σ J u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
