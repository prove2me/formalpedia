-- Prove2me | solution 2 for GlobalTheory.GoodDefinite.good_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:39.898488+00:00
-- url     : https://prove2.me/submissions/cf243dbe-671a-4292-9207-141a2c49a471

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsProperSemiAbelianTripleOfAbelianLocusEqUniv
import Definitions.hex_fa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFramedPointGoodReductionDefiniteSignatur
import Theorems.hex_82.hex_ef.Thm_GlobalTheory_GoodDefinite_abLocus_eq_univ_of_definite
import Theorems.hex_96.hex_54.Thm_GlobalTheory_GoodProper_isProper_of_abLocus_eq_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts GlobalTheory.DefiniteAbelian
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GoodDefinite
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.GoodDefinite
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), Dw.q = 0 →
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), Good y := by
  intro E _ _ _ H Dw l Xo c hq T io y
  obtain ⟨G, t', m₁, m₂, -⟩ := y.2.2
  exact ⟨G, t', m₁, m₂, GlobalTheory.GoodProper.isProper_of_abLocus_eq_univ E H Dw l Xo T _ G t' m₁ m₂
    (abLocus_eq_univ_of_definite Xo hq T _ G t' m₁ m₂)⟩
end GlobalTheory.GoodDefinite
