-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:04.793645+00:00
-- url     : https://prove2.me/submissions/8f9137d4-be1a-4c7e-9ab6-368ea69ea434

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff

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
theorem _root_.solution (v : FinitePlace L) {x : L} (hx : v x ≤ 1) :
    ∃ (s r : 𝓞 L), s ∉ v.maximalIdeal.asIdeal ∧ (s : L) * x = r := by
  rw [place_le_one_iff] at hx
  obtain ⟨n, d, h | h⟩ := v.maximalIdeal.exists_primeCompl_mul_eq_or_mul_eq (K := L) x
  · exact ⟨d, n, d.2, by rw [mul_comm]; exact h⟩
  · refine ⟨n, d, fun hn => ?_, by rw [mul_comm]; exact h⟩
    have h1 := congrArg (v.maximalIdeal.valuation L) h
    rw [map_mul] at h1
    have hd : v.maximalIdeal.valuation L (algebraMap (𝓞 L) L d) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact d.2
    have hn' : v.maximalIdeal.valuation L (algebraMap (𝓞 L) L n) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hn
    have key : v.maximalIdeal.valuation L x * v.maximalIdeal.valuation L (algebraMap (𝓞 L) L n) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hx) hn'
    rw [h1, hd] at key
    exact lt_irrefl _ key
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
