-- Prove2me | solution 1 for Formalism.L2.G.adExt_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:33.070922+00:00
-- url     : https://prove2.me/submissions/c6850e5d-07be-4823-b6bb-117073d81563

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) :
    AdExt ((T u).cls0).lev (embT D) D.what₂.embLL (embFr T u) ((T u).cls0).y := by
  intro x
  have h1 : (D.fm u).emb 0 x ∈ (D.fm u).Fi 0 := ((((T u).val0).rat _).1 ⟨x, rfl⟩).1
  obtain ⟨fa, hfa, e⟩ := (((T u).val0).Fi _).1 h1
  exact ⟨fa, hfa.1, fun c => congrFun e c⟩
end Formalism.L2.G
