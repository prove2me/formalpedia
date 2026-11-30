-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigExact.eigSp_eq_eigenSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:09:59.700383+00:00
-- url     : https://prove2.me/submissions/4848b7ad-21a2-4d8f-a91d-3aef4674a084

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_da.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmTypeEigenMultiplicityOfDensePrimes
import Definitions.hex_81.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenDecompositionExactSequence
import Theorems.hex_0d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_EigExact_mem_eigSp_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigExact
namespace GlobalTheory.CompanionTheory.Ar.EigExact
theorem _root_.solution {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]
    (ρ : O →+* Module.End k V) (τ : O →+* k) : eigSp ρ τ = EigenSplit.eigenSub ρ τ := by
  ext x
  rw [mem_eigSp_iff, EigenSplit.mem_eigenSub]
end GlobalTheory.CompanionTheory.Ar.EigExact
