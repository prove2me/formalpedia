-- Prove2me | solution 2 for GlobalTheory.T.isProper_semiAbelian_triple_of_abelianLocus_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:30.626487+00:00
-- url     : https://prove2.me/submissions/f36f3acd-42ec-4cd9-9cdc-9635b3e32b82

import Mathlib
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsProperSemiAbelianTripleOfAbelianLocusEqUniv
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_27.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsProperSemiAbelianTripleOfAbelianLocusEqUnivStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_54.Thm_GlobalTheory_GoodProper_isProper_of_abLocus_eq_univ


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (T : CDVR) (x : Sp T.Fr ⟶ Xo.X) (G : SAB H (Sp T.V)) (t' : SAB H (Sp T.Fr)) (_ : SABMap t' Xo.univ.t x) (_ : SABMap t' G (spMap (algebraMap T.V T.Fr))), abLocus G.G = Set.univ → IsProper G.G.hom := by
  first | exact @GlobalTheory.GoodProper.isProper_of_abLocus_eq_univ | exact GlobalTheory.GoodProper.isProper_of_abLocus_eq_univ | (intros; apply GlobalTheory.GoodProper.isProper_of_abLocus_eq_univ <;> assumption)
end _root_.GlobalTheory.T
