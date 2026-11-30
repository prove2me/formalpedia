-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:18.230817+00:00
-- url     : https://prove2.me/submissions/9b76b68c-5b17-4ade-8ef5-d1ce36e85aef

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) : Fintype.card (D.host.E →+* ℂ) = 2 * D.R.f := by
  rw [NumberField.Embeddings.card]
  have h2 : Module.finrank ℚ D.host.E = 4 * D.R.ord := D.host.finrank_cmField
  rw [h2]
  show 4 * D.R.ord = 2 * (2 * D.R.ord)
  ring
end Formalism.MainNotions.BridgeLemma₂
