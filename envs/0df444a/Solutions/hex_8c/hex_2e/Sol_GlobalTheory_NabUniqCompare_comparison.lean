-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:16:08.74548+00:00
-- url     : https://prove2.me/submissions/3a41e735-1b7d-4a4b-bd33-4374a4115516

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_NabUniqCompare_chartVal_eq
import Theorems.hex_e2.hex_af.Thm_GlobalTheory_NabUniqCompare_nabUnique_iff
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_NabUniqCompare_uniqueOn_span_iff
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_NabUniqCompare_span_harmA_eq
import Theorems.hex_3e.hex_ae.Thm_GlobalTheory_NabUniqCompare_uniqueOn_top_iff
import Theorems.hex_c8.hex_74.Thm_GlobalTheory_NabUniqCompare_thExprUniqSt_iff_nabUnique
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (S : Type) [CommRing S] [Algebra c.F S] [Algebra ℚ S]
      (y : FrPt Xo c S) (C : ChartAt Xo c y) (k n : ℕ) (f : Fin n → MvPowerSeries (Fin 1 × Fin C.d) S)
      (P : MvPolynomial (LtN Dw n) c.F),
      Formalism.MainNotions.ModuliIntegralCharts.H1.chartVal C k f P = GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues.chartVal Xo c C k f P) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l), NabUnique Xo c ↔ UniqueOn Xo c fun n P => ∃ a, P ∈ harmA c a n) ∧
    (Formalism.MainNotions.ModuliIntegralCharts.H1.ThExprUniqSt ↔
      ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
        (Xo : Moduli Dw l) (c : Coeff l), NabUnique Xo c) :=
  ⟨fun _ _ _ _ _ _ _ Xo c _ _ _ _ _ _ C k _ f P => chartVal_eq Xo c C k f P,
    fun _ _ _ _ _ _ _ Xo c => by
      rw [nabUnique_iff, ← uniqueOn_top_iff, ← uniqueOn_span_iff,
        ← uniqueOn_span_iff Xo c fun n P => ∃ a, P ∈ harmA c a n]
      simp only [span_harmA_eq],
    thExprUniqSt_iff_nabUnique⟩
end GlobalTheory.NabUniqCompare
