-- Prove2me | solution 1 for Formalism.L2.SG.PackageTie.packageTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:22.789044+00:00
-- url     : https://prove2.me/submissions/0777bef9-7457-4dc6-b015-2863905ec216

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Theorems.hex_f8.hex_9c.Thm_Formalism_L2_SG_PackageTie_tie_ofSData
import Theorems.hex_23.hex_3b.Thm_Formalism_L2_SG_PackageTie_linkS_of_terms_conclusion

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable (D : D7) (L : SizeData₂ D)
namespace Formalism.L2.SG.PackageTie
theorem _root_.solution : TermRelationsExist D L := by
  intro hb Ri h u u' hne
  obtain ⟨hexp, habs, hid, hK2, ι, hι, G, de, T, du, du', hS, hP, hV, hPB⟩ := h u u' hne
  exact linkS_of_terms_conclusion D L (ofSData D.s u u' (Ri u u')) (Equiv.refl _) hsEmb G de T L.sc.b du du' hS
    (tie_ofSData D.s u u' (Ri u u')) hP hV hexp habs hid hK2 hb hPB
end Formalism.L2.SG.PackageTie
