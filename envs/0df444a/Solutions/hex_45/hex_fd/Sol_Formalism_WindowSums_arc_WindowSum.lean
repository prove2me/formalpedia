-- Prove2me | solution 1 for Formalism.WindowSums.arc_WindowSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:37:35.563825+00:00
-- url     : https://prove2.me/submissions/1ca1569d-46fb-4a21-a2e1-a09040039e17

import Definitions.hex_19.hex_31.Def_Formalism_WindowSums_AnnihilatorPolynomials_DistinctTerms
import Definitions.hex_14.hex_04.Def_Formalism_WindowSums_AnnihilatorPolynomials_LeOfPowMemIdealOfDistinctTerms
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
import Definitions.hex_79.hex_85.Def_Formalism_WindowSums_AnnihilatorPolynomials_EvalOneSmulDecomposition
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_fe.hex_8b.Def_Formalism_WindowSums_AnnihilatorPolynomials_WindowSum
import Definitions.hex_40.hex_91.Def_Formalism_WindowSums_AnnihilatorPolynomials_Lagrange
import Definitions.hex_39.hex_14.Def_Formalism_WindowSums_StatementRelay
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Theorems.hex_64.hex_90.Thm_Formalism_WindowSums_sum_padicValInt_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WindowSums
namespace Formalism.WindowSums
theorem _root_.solution : WindowSum := sum_padicValInt_le
end Formalism.WindowSums
