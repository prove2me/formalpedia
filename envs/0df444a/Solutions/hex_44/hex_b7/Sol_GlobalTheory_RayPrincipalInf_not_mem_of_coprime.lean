-- Prove2me | solution 1 for GlobalTheory.RayPrincipalInf.not_mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:46.195466+00:00
-- url     : https://prove2.me/submissions/e81879c0-dcb9-4b54-8125-c88caa2e3121

import Mathlib
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRayPrincipalIdealsInfOfUnitsPmOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayPrincipalInf
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayPrincipalInf
theorem _root_.solution {𝔞 𝔭 : Ideal (𝓞 K)} {b : 𝓞 K} (h : IsCoprime (Ideal.span {b}) 𝔞) (hle : 𝔞 ≤ 𝔭)
    (hp : 𝔭 ≠ ⊤) : b ∉ 𝔭 := by
  intro hb
  apply hp
  rw [Ideal.isCoprime_iff_sup_eq] at h
  rw [eq_top_iff, ← h]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hb) hle
end GlobalTheory.RayPrincipalInf
