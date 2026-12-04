-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_lam_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:40:28.028059+00:00
-- url     : https://prove2.me/submissions/83e692c5-f541-4e08-9c2e-b7cea19db9cd

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Theorems.hex_67.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_le_one_of_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) {x : D.host.E}
    (hx : x ∈ (1 : IdE D)) : ‖lam (embQ τ x)‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx
  apply norm_le_one_of_int
  have ha : IsIntegral ℤ (algebraMap (𝓞 D.host.E) D.host.E a) := by
    first
      | exact NumberField.RingOfIntegers.isIntegral_coe a
      | exact a.2
      | exact isIntegral_algebraMap.tower_top
  obtain ⟨P, hm, hP⟩ := ha
  refine ⟨P, hm, ?_⟩
  have e1 := congrArg (lam.comp (embQ τ)) hP
  rw [Polynomial.hom_eval₂, map_zero] at e1
  convert e1 using 2
  all_goals first
    | exact RingHom.ext_int _ _
    | rfl
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
