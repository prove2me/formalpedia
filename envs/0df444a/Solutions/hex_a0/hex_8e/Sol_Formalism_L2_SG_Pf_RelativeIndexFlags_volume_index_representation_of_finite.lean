-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.volume_index_representation_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:53:16.304542+00:00
-- url     : https://prove2.me/submissions/e1ea6b50-be43-4ed8-9926-0dec6587c8dc

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_60.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_VolumeIndexRepresentationNonzero
import Definitions.hex_1b.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_RelIndexInfRightNeZero
import Definitions.hex_fd.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_Development
import Theorems.hex_ac.hex_43.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_stabInt_le_loGen
import Theorems.hex_ac.hex_f3.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_ratio_cj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
  (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution (hC : StabAutConjP D u u' F0 what₂) (hFin : VolIdxFinP D u u' F0 what₂)
    (hU : UniConjIdx (D.R.rS + 1) D.host.E) : Formalism.L2.SG.Pf.RelativeIndexFlags.VolumeIndexRepresentationNonzero D u u' F0 what₂ := by
  intro δ M hAg t w F₁ F₂ L₁ U₁ L₂ U₂ hrel hgen h1 hG1 h2 hG2
  obtain ⟨g, hg, he⟩ := hC t w F₁ F₂ L₁ U₁ L₂ U₂ h1 h2
  obtain ⟨a1, a2⟩ := hFin δ M hAg t w F₁ L₁ U₁ hrel hgen h1 hG1
  obtain ⟨b1, b2⟩ := hFin δ M hAg t w F₂ L₂ U₂ hrel hgen h2 hG2
  rw [he] at b1 b2
  change ratio (stabAut D u u' F0 what₂ t F₁ L₁) (stabInt D u u' δ M w) =
    ratio (stabAut D u u' F0 what₂ t F₂ L₂) (stabInt D u u' δ M w)
  rw [he]
  symm
  exact ratio_cj_of _ _ g a1 a2 b1 b2
    (hU _ g hg (stabInt_le_loGen D u u' δ M w))
end Formalism.L2.SG.Pf.RelativeIndexFlags
