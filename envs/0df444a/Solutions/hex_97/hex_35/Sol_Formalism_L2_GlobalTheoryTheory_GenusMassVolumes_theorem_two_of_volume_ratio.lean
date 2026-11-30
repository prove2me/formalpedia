-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_two_of_volume_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:53:43.454375+00:00
-- url     : https://prove2.me/submissions/baf93332-381c-4704-aecb-f504cb0edb6b

import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hV : VolRatioTrue D) (hT : VolTie D) : Conclusion2 D := by
  letI := D.host.cmStar
  intro W P Q hS hsig hM s hs
  obtain ⟨x, hx, W', ι, hι, hr, hS', hsig', hvol⟩ := hV W P Q hS hsig hM s hs
  refine ⟨x, hx, W', ι, hι, hr, hS', hsig', ?_⟩
  obtain ⟨⟨μ, hμ⟩, hall⟩ := hT W P Q hS hsig
  obtain ⟨⟨F0, hF0⟩, hF⟩ := hall μ hμ
  have hsig'' : ∀ τ, W'.sig τ = ((if s then P - 1 else P), (if s then Q else Q - 1)) := by
    intro τ; rw [hsig' τ]; cases s <;> rfl
  obtain ⟨⟨μ', hμ'⟩, hall'⟩ := hT W' _ _ hS' hsig''
  obtain ⟨⟨F1, hF1⟩, hF'⟩ := hall' μ' hμ'
  have e := hvol μ F0 μ' F1 hμ hF0 hμ' hF1
  rw [hF F0 hF0, hF' F1 hF1, ENNReal.toReal_ofReal (D.vol_pos W).le,
    ENNReal.toReal_ofReal (D.vol_pos W').le] at e
  exact e
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
