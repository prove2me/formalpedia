-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:11:25.861538+00:00
-- url     : https://prove2.me/submissions/537e749d-970d-45f1-939d-47a434cf95cd

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 L) W] (v : FinitePlace L) (A B : Submodule (𝓞 L) W) :
    locAt v (A ⊓ B) = locAt v A ⊓ locAt v B := by
  ext x
  simp only [Submodule.mem_inf, mem_locAt]
  constructor
  · rintro ⟨t, ht, hA, hB⟩
    exact ⟨⟨t, ht, hA⟩, ⟨t, ht, hB⟩⟩
  · rintro ⟨⟨s, hs, hA⟩, ⟨t, ht, hB⟩⟩
    refine ⟨s * t, fun h => ?_, ?_, ?_⟩
    · rcases v.maximalIdeal.isPrime.mem_or_mem h with h | h
      · exact hs h
      · exact ht h
    · rw [mul_comm, mul_smul]
      exact A.smul_mem t hA
    · rw [mul_smul]
      exact B.smul_mem s hB
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
