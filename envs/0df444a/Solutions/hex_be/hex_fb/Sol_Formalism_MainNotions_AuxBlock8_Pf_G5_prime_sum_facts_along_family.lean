-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:18.98553+00:00
-- url     : https://prove2.me/submissions/0623e192-e19c-48ce-8be4-3ac220e7a8c0

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Theorems.hex_dd.hex_1e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_prime_sum_facts_eventually
import Theorems.hex_80.hex_f2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_prime_sum_facts_of_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (K : Consts) (hK : K.Nonneg) (C31 Ce Cm : ℝ) (C : ℝ)
    (hC : 0 ≤ C) (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)) (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i))
    (hA : AdmFam Fm K X Y C31 Ce Cm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      PrimeSumNumericFacts (Fm.D x i) (Fm.L x i) K C ((Fm.L x i).sc.b ^ (x ^ (-(eps / 2)))) := by
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    have := (Fm.L 0 i).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨x1, _, H1⟩ := hA (eps / 48) (by positivity)
  obtain ⟨x2, H2⟩ := Filter.eventually_atTop.1 (Nu.prime_sum_facts_eventually eps K hK (40 * C) (by positivity))
  refine ⟨max (Fm.x1 + 1) (max x1 x2), fun x hx i => ?_⟩
  have h0 : Fm.x1 < x := by have := le_trans (le_max_left _ _) hx; linarith
  have h1 : x ≥ x1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h2 : x ≥ x2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨_, _, _, _, a5, _, _, _, _, _, _, aSz⟩ := H1 x h1 i
  exact prime_sum_facts_of_scaled hC
    (H2 x h2 (Fm.D x i) (Fm.L x i) (Fm.L_x x i h0) (Fm.L_eps x i) aSz.1 (Fm.params x h0 i) a5)
end Formalism.MainNotions.AuxBlock8.Pf.G5
