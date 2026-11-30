-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.galois_clause_iff_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:40.405778+00:00
-- url     : https://prove2.me/submissions/1b9fcdcc-e7e4-4f58-94fe-53e6185a3d3b

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_fd.hex_33.Thm_Formalism_MainNotions_SumRepresentations_Del_holds
import Theorems.hex_55.hex_0c.Thm_Formalism_MainNotions_SumRepresentations_At_galois_clause_iff_reduced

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
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (D : D7) : ConclusionG5 D ↔ ReducedGaloisClause D :=
  forall_congr' fun i => At.galois_clause_iff_reduced D.nd D.naut i (Del_holds D i)
end Formalism.MainNotions.SumRepresentations
