-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.multiplicity_statement_iff_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:22:17.205767+00:00
-- url     : https://prove2.me/submissions/c41fb686-48d5-4795-87a2-e4914cad691f

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_3d.hex_9b.Thm_Formalism_MainNotions_SumRepresentations_multiplicity_statement_iff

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
theorem _root_.solution (D : D7) (hInt : Rows.IsotInternal D.what₂) (h42 : Conclusion42 D) : ConclusionZ D ↔ ReducedMultiplicityStatement D :=
  forall_congr' fun i => multiplicity_statement_iff D.nd D.naut i hInt (h42 i)
end Formalism.MainNotions.SumRepresentations
