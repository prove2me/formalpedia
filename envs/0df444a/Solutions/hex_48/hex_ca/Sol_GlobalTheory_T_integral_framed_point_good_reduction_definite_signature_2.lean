-- Prove2me | solution 2 for GlobalTheory.T.integral_framed_point_good_reduction_definite_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:48:07.316872+00:00
-- url     : https://prove2.me/submissions/25285f6f-ddd7-433f-aa4f-fe0b6c4cde4d

import Mathlib
import Definitions.hex_fa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFramedPointGoodReductionDefiniteSignatur
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFramedPointGoodReductionDefiniteSignaturStatement
import Theorems.hex_ad.hex_58.Thm_GlobalTheory_GoodDefinite_good_of_definite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), Dw.q = 0 → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), Good y := by
  first | exact @GlobalTheory.GoodDefinite.good_of_definite | exact GlobalTheory.GoodDefinite.good_of_definite | (intros; apply GlobalTheory.GoodDefinite.good_of_definite <;> assumption)
end _root_.GlobalTheory.T
