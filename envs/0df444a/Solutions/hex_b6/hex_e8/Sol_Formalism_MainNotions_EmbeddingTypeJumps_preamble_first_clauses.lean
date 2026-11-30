-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypeJumps.preamble_first_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:55:30.004013+00:00
-- url     : https://prove2.me/submissions/4018348b-e387-44dc-be51-efb0809c326f

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Theorems.hex_d1.hex_76.Thm_Formalism_MainNotions_EmbeddingTypeJumps_local_pre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
namespace Formalism.MainNotions.EmbeddingTypeJumps
theorem _root_.solution (D : D7) (i : D.nd.Loc) (hl : D.nd.l i = D.host.q ∨ D.nd.l i = D.host.d)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    (∃ y : Formalism.BasicNotions.Loc.Om (D.nd.l i), y ^ 2 = -(D.nd.l i : Formalism.BasicNotions.Loc.Om (D.nd.l i)) ∧
      (D.nbr i w hw).Kw.1 = Formalism.BasicNotions.Loc.K0 (D.nbr i w hw).Kw ⊔
        IntermediateField.adjoin ℚ_[D.nd.l i] {y}) ∧
    (D.nbr i w hw).Kw.1 ≤ Formalism.BasicNotions.Loc.Ks (D.nbr i w hw).Kw 1 :=
  local_pre D.host ((D.nbr i w hw).j.comp (algebraMap D.host.E D.nd.Om)) hl (D.nbr i w hw).Kw
    (D.nbr i w hw).j_E (D.nbr i w hw).j_dense
end Formalism.MainNotions.EmbeddingTypeJumps
