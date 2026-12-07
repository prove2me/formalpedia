-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckePartial.partial_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:55.214284+00:00
-- url     : https://prove2.me/submissions/09cde4dd-26e4-4980-8084-b1134ab1be64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_cd.hex_a8.Thm_GroundTheory_Automorphic_GodementSection_hasSum_partialLFunction
import Theorems.hex_bc.hex_51.Thm_GroundTheory_Global_HeckeCharacter_hasSum_LFunction
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial
namespace GlobalTheory.CompanionTheory.HeckePartial
theorem _root_.solution (c : HeckeCharacter ℚ) {s : ℂ} (hs : 1 < s.re) :
    partialLFunction c c.conductorPrimes s = c.LFunction s := by
  refine (GroundTheory.Automorphic.GodementSection.hasSum_partialLFunction c _ hs).unique ?_
  convert c.hasSum_LFunction hs using 2 with I
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨v, hv, hd⟩ := h
    rw [c.coeff_of_not, zero_mul]
    rintro ⟨-, hco⟩
    have hd' := c.mem_conductorPrimes.1 hv
    have h1 : v.asIdeal ∣ 1 := by
      rw [Ideal.isCoprime_iff_sup_eq] at hco
      have := Ideal.dvd_iff_le.1 hd
      have h2 := Ideal.dvd_iff_le.1 hd'
      rw [Ideal.one_eq_top, ← hco, Ideal.dvd_iff_le]
      exact sup_le this h2
    exact v.isPrime.ne_top (by
      rw [Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff] at h1
      exact h1)
end GlobalTheory.CompanionTheory.HeckePartial
