-- Prove2me | solution 1 for Formalism.L2.Ker.local_factor_over_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:57:24.142968+00:00
-- url     : https://prove2.me/submissions/1a6e4ae0-6821-4f07-a107-92d9910c32d2

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_11.hex_8d.Thm_Formalism_L2_Ker_ab_norm_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable (X : Fields)
namespace Formalism.L2.Ker
theorem _root_.solution : OverTwo := by
  intro X hX P P' h
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨s1, hs1, hs1'⟩ := exists_mem_notMem h1
  obtain ⟨s2, hs2, hs2'⟩ := exists_mem_notMem h2
  obtain ⟨a, ha, haP, haQ⟩ : ∃ a ∈ P'.asIdeal, a ∉ P.asIdeal ∧ a ∉ (conjPrime₂ P).asIdeal := by
    by_cases c1 : s1 ∈ (conjPrime₂ P).asIdeal
    · by_cases c2 : s2 ∈ P.asIdeal
      · refine ⟨s1 + s2, Ideal.add_mem _ hs1 hs2, ?_, ?_⟩
        · intro hm
          exact hs1' ((Ideal.add_mem_iff_left _ c2).1 hm)
        · intro hm
          exact hs2' ((Ideal.add_mem_iff_right _ c1).1 hm)
      · exact ⟨s2, hs2, c2, hs2'⟩
    · exact ⟨s1, hs1, hs1', c1⟩
  obtain ⟨k, hk⟩ := ab_norm_int X hX a
  have hk1 : k ∈ P'.asIdeal.under (𝓞 X.F) := by
    rw [Ideal.mem_under, hk]
    exact Ideal.mul_mem_right _ _ ha
  rw [h, Ideal.mem_under, hk] at hk1
  rcases P.isPrime.mem_or_mem hk1 with h3 | h3
  · exact haP h3
  · exact haQ ((mem_conjP P a).2 h3)
end Formalism.L2.Ker
