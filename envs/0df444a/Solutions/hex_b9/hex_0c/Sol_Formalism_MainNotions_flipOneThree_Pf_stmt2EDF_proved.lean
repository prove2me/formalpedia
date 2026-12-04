-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.stmt2EDF_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:09.024131+00:00
-- url     : https://prove2.me/submissions/0bf9cc99-3aea-4e7a-93f8-bd6258969967

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Theorems.hex_18.hex_af.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_closed_form_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (Fm : Formalism.MainNotions.DFamP) : UniformEpsilonConclusionClosedOfHypothesesClosed Fm := by
  intro hA
  by_cases hne : ∃ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52) (x : _), Nonempty ((Fm ε h0 h1).Ix x)
  · obtain ⟨ε, h0, h1, x, ⟨i⟩⟩ := hne
    have hD : AdmBE ((Fm ε h0 h1).D x i) := by
      intro Cc hCc
      obtain ⟨T0, hT0, k0⟩ := hA Cc hCc
      refine ⟨T0, hT0, fun C₀ hC₀ => ?_⟩
      obtain ⟨T1, hT1, k1⟩ := k0 C₀ hC₀
      refine ⟨T1, hT1, fun CE1 CE2 Cm e1 e2 e3 => ?_⟩
      obtain ⟨T2, hT2, k2⟩ := k1 CE1 CE2 Cm e1 e2 e3
      refine ⟨T2, hT2, fun CH hCH => ?_⟩
      obtain ⟨CA, Ckap, Ct, Cs, a1, a2, a3, a4, hP⟩ := k2 CH hCH
      exact ⟨CA, Ckap, Ct, Cs, a1, a2, a3, a4, hP ε h0 h1 x i⟩
    obtain ⟨T0, hT0, k0⟩ := theorem_I_closed_form_holds ((Fm ε h0 h1).D x i) hD
    refine ⟨T0, hT0, fun C₀ hC₀ => ?_⟩
    obtain ⟨T2, C, hT2, hC, k2⟩ := k0 C₀ hC₀
    refine ⟨T2, C, hT2, hC, fun CH hCH => ?_⟩
    intro ε' h0' h1' x' i'
    exact k2 CH hCH
  · refine ⟨1, one_pos, fun C₀ _ => ⟨1, 1, one_pos, one_pos, fun CH _ => ?_⟩⟩
    intro ε h0 h1 x i
    exact absurd ⟨ε, h0, h1, x, ⟨i⟩⟩ hne
end Formalism.MainNotions.flipOneThree.Pf
