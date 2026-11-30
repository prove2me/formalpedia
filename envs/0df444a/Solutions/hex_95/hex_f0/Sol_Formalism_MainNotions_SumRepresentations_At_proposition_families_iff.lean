-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.At.proposition_families_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:27.804991+00:00
-- url     : https://prove2.me/submissions/1960f760-67a3-4361-bab5-31f5c2a56943

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_SumRepresentations_charpoly_clause_of_chebotarev
import Theorems.hex_2a.hex_b8.Thm_Formalism_MainNotions_SumRepresentations_residual_charpoly_of_chebotarev_clause
import Theorems.hex_16.hex_1e.Thm_Formalism_MainNotions_SumRepresentations_exists_GoodR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.SumRepresentations.At
theorem _root_.solution (hC : Cheb N) (hO : OLarge N A) (i : N.Loc) : Conclusion41 N A i ↔ ReducedFamilyProposition N A i :=
  ⟨fun h => ⟨h.1.1, h.2.1, fun r hr => ⟨(h.2.2 r hr).2.1, (h.2.2 r hr).2.2.1.1, (h.2.2 r hr).2.2.2⟩⟩,
    fun h => ⟨⟨h.1, exists_GoodR N A hO i h.1⟩, h.2.1, fun r hr => ⟨charpoly_clause_of_chebotarev N hC i r hr, (h.2.2 r hr).1,
      ⟨(h.2.2 r hr).2.1, residual_charpoly_of_chebotarev_clause N i r (charpoly_clause_of_chebotarev N hC i r hr)⟩, (h.2.2 r hr).2.2⟩⟩⟩
end Formalism.MainNotions.SumRepresentations.At
