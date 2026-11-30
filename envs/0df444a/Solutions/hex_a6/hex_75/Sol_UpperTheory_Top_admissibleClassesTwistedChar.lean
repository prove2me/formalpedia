-- Prove2me | solution 1 for UpperTheory.Top.admissibleClassesTwistedChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:38.726979+00:00
-- url     : https://prove2.me/submissions/99454043-0524-4285-b7ce-c251f42c4ed2

import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_63.hex_88.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_SizeDefs
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Theorems.hex_3a.hex_56.Thm_UpperTheory_Top_admissible_ranks_of_CMDatum
import Theorems.hex_1a.hex_5c.Thm_GlobalTheory_EX_exists_ranks_rankVal_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC HostParam.Seam GlobalTheory.EX
namespace UpperTheory.Top
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (φ : Frame) (H0 : HostAx φ),
    s.eps = eps → x0 ≤ s.x → s.x ^ (2 + 8 * s.eps) ≤ (φ.ord : ℝ) → (φ.ord : ℝ) ≤ 2 * s.x ^ (2 + 8 * s.eps) →
    ∃ (R : Ranks) (h : R.toFrame = φ), RankVal s R ∧ admitted R (h ▸ H0) := by
  intro eps heps heps'
  obtain ⟨x0, hx0⟩ := GlobalTheory.EX.exists_ranks_rankVal_frame eps heps heps'
  refine ⟨x0, fun s φ H0 hs hx hlo hup => ?_⟩
  obtain ⟨R, h, hRV⟩ := hx0 s hs hx φ hlo hup
  exact ⟨R, h, hRV, admissible_ranks_of_CMDatum R _⟩
end UpperTheory.Top
