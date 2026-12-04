-- Prove2me | solution 1 for PositivityTheory.ThK.split_character_fixes_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:00:02.399231+00:00
-- url     : https://prove2.me/submissions/f5850114-7f2f-4ce3-96b0-18d805e77793

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_0b.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearActInt
import Definitions.hex_e6.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearActAlg
import Definitions.hex_c2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DblCoordUnique
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearAct
import Theorems.hex_29.hex_c4.Thm_PositivityTheory_ThK_LinAct_weilB_fix
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.WeilM MeasureTheory PositivityTheory.ThKH.Evl
open PositivityTheory PositivityTheory.ThK
namespace PositivityTheory.ThK
theorem _root_.solution : LinearAct := by
  intro k _ _ _ _ _ _ K _ _ _ _ c ψ hK ⟨ξ₀, hq⟩ hc h1 m n N κ _ JA JB d χ Cy om l hA _ hL ⟨_, d', hd', hW⟩ hev g φ hφ
  have := hK.nontrivial
  refine LinAct.weilB_fix hc h1 hq hA hL d' _ hW l ?_ hev.1 g φ hφ
  rintro _ ⟨z, rfl⟩ φ hφ
  have e := hev.2 zᵀ φ hφ
  rw [Darboux.rho, ← hd', transpose_mul, transpose_transpose, transpose_transpose] at e
  exact e
end PositivityTheory.ThK
