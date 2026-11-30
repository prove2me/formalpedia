-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restKapNum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:14:23.782673+00:00
-- url     : https://prove2.me/submissions/a60c18d1-64d4-44ea-aa13-56618bc2c0fc

import Definitions.hex_25.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockEqSum
import Definitions.hex_7f.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFCoarse
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_c0.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
import Definitions.hex_41.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFFinal
import Theorems.hex_75.hex_53.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseMultAt_of
import Theorems.hex_d6.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_kapNumAt_of
import Theorems.hex_58.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_trueDegAt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h52 : Formalism.MainNotions.CovariantDegrees.FactorialUnitDecomposition D) (hO : RestOPlus) : RestKapNum := by
  unfold RestKapNum TransportedAlt
  unfold RestOPlus TransportedAlt at hO
  intro Cc hCc
  obtain ⟨T0, hT0, h0⟩ := hO Cc hCc
  refine ⟨T0, hT0, fun C0 hC0 => ?_⟩
  obtain ⟨T1, hT1, h1⟩ := h0 C0 hC0
  refine ⟨T1, hT1, fun CE1 CE2 Cm hE1 hE2 hCm => ?_⟩
  obtain ⟨T2, hT2, h2⟩ := h1 CE1 CE2 Cm hE1 hE2 hCm
  refine ⟨T2, hT2, fun CYb Cde Ck CD Cb ha hb hc hd he => ?_⟩
  have hOP := h2 CYb Cde Ck CD Cb ha hb hc hd he
  exact kapNumAt_of h52 (trueDegAt_of hOP) (coarseMultAt_of hOP)
end Formalism.MainNotions.ColumnSystems.Pf
