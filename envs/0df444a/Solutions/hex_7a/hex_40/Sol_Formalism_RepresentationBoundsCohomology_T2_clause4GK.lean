-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.T2.clause4GK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:16.241386+00:00
-- url     : https://prove2.me/submissions/afc60bdc-fd3b-4924-921a-bf662bff49d2

import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Definitions.hex_05.hex_64.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_H2MapInjectiveStatement
import Definitions.hex_95.hex_8e.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatClose
import Definitions.hex_5e.hex_b8.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatInv
import Definitions.hex_34.hex_a5.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatIso
import Definitions.hex_8f.hex_47.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_Clause4GK
import Theorems.hex_3f.hex_6a.Thm_Formalism_RepresentationBoundsCohomology_T2_clause4
import Theorems.hex_76.hex_3b.Thm_ReciprocityTheory_ChartRestriction_T2_natInv_all_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsFGTop NatInv)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.T2
namespace Formalism.RepresentationBoundsCohomology.T2
theorem _root_.solution : CupClauseGK := by
  intro p _ K O _ _ _ _ A T' G _ _ _ _ _ _ _ _ r χ E Dw _ ε hK hO e hε hA
  obtain ⟨F⟩ := ReciprocityTheory.ChartRestriction.T2.natInv_all_iso hK hO e (ε := ε.comp Dw.subtype) hε
  exact clause4 O A T' G r χ E Dw ε hA ⟨F⟩
end Formalism.RepresentationBoundsCohomology.T2
