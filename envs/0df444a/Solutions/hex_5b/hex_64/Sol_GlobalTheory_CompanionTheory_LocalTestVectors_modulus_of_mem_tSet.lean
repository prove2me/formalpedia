-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalTestVectors.modulus_of_mem_tSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:13.507483+00:00
-- url     : https://prove2.me/submissions/2c81fd0c-0818-4db7-8313-ba64ceadb31a

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Theorems.hex_fc.hex_e8.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_modulus_of_decomp
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LocalTestVectors
theorem _root_.solution {S : Set (GL (Fin 2) F)} (hSK : S ⊆ GL2LocalData.K2 F) {p} (hp : p ∈ tSet S) :
    modulus (p.1 : F) = 1 ∧ modulus (p.2.1 : F) = 1 := by
  obtain ⟨hk, x, u, hu, h⟩ := hp
  obtain ⟨h1, h2⟩ := modulus_of_decomp hk (hSK hu) h
  refine ⟨?_, h2⟩
  rw [Units.val_mul, modulus_mul, h2, mul_one] at h1
  exact h1
end GlobalTheory.CompanionTheory.LocalTestVectors
