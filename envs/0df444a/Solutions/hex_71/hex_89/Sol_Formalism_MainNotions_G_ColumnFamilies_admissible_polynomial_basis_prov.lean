-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_polynomial_basis_prov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:35.123761+00:00
-- url     : https://prove2.me/submissions/d517bd45-171a-4de0-9491-a5afd8a6d3a9

import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_4d.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_KcolEqPathWord
import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
import Definitions.hex_de.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExtendByZeroRestrictOfVanish
import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Theorems.hex_a7.hex_cd.Thm_Formalism_MainNotions_G_ColumnFamilies_admissible_polynomial_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.HyperplaneRank D := admissible_polynomial_basis D
end Formalism.MainNotions.G.ColumnFamilies
