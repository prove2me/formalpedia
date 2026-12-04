-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.theorem_I_family_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:14.690651+00:00
-- url     : https://prove2.me/submissions/1afd0f71-89f4-48e9-be9d-84b102b97981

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : SecondPartFamilyClosed Fm := by
  intro hA
  by_cases hne : ∃ x, Nonempty (Fm.Ix x)
  · obtain ⟨x, ⟨i⟩⟩ := hne

    have hD : AdmBE (Fm.D x i) := by
      intro Cc hCc
      obtain ⟨T0, hT0, h0⟩ := hA Cc hCc
      refine ⟨T0, hT0, fun C₀ hC₀ => ?_⟩
      obtain ⟨T1, hT1, h1⟩ := h0 C₀ hC₀
      refine ⟨T1, hT1, fun CE1 CE2 Cm e1 e2 e3 => ?_⟩
      obtain ⟨T2, hT2, h2⟩ := h1 CE1 CE2 Cm e1 e2 e3
      refine ⟨T2, hT2, fun CH hCH => ?_⟩
      obtain ⟨CA, Ckap, Ct, Cs, a1, a2, a3, a4, hP⟩ := h2 CH hCH
      exact ⟨CA, Ckap, Ct, Cs, a1, a2, a3, a4, hP x i⟩

    obtain ⟨T0, hT0, h0⟩ := theorem_I_closed_form_holds (Fm.D x i) hD
    refine ⟨T0, hT0, fun C₀ hC₀ => ?_⟩
    obtain ⟨T2, C, hT2, hC, h2⟩ := h0 C₀ hC₀
    refine ⟨T2, C, hT2, hC, fun CH hCH => ?_⟩
    intro x' i'
    exact h2 CH hCH
  · refine ⟨1, one_pos, fun C₀ _ => ⟨1, 1, one_pos, one_pos, fun CH _ => ?_⟩⟩
    intro x i
    exact absurd ⟨x, ⟨i⟩⟩ hne
end Formalism.MainNotions.flipOneThree.Pf
