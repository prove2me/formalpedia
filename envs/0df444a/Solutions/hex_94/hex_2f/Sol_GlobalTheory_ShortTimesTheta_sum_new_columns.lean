-- Prove2me | solution 1 for GlobalTheory.ShortTimesTheta.sum_new_columns
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:13.979539+00:00
-- url     : https://prove2.me/submissions/6ddf3156-98fe-4bc3-9323-5b291e994854

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffMoreColumns
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsBetaUnitBlock
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValueStatement
import Definitions.hex_d8.hex_9e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BaseClassMove
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevel
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_07.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TotalDegreeLeOfRowDeg
import Definitions.hex_75.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortMulThetaMemSpan
import Theorems.hex_3f.hex_f6.Thm_GlobalTheory_ShortTimesTheta_card_cover
import Theorems.hex_d7.hex_83.Thm_GlobalTheory_ShortTimesTheta_eq_mk_iff
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_ShortTimesTheta_sum_char
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortTimesTheta
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.FormTies GlobalTheory.IndefiniteRowSideFullHecke.BlockLatticeAdmissibility
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
theorem solution [Fintype (ConjQ Dw l)] {n : ℕ} (d : DeltaDat Xo c n) (hd : d.IsLev) {m : ℕ} (x : Fin m → Dw.La)
    (q : Fin m → LevQ Dw d.l₂) :
    (∑ x' : Fin m → ConjQ Dw l, zetaM c ^ (-pairL (l := l) (fun b => qRep (x' b)) (fun b => (d.pd : 𝓞 E) • x b)) *
        zetaM c ^ pairL (l := l) (fun b => qRep (x' b)) (fun b => levRep (q b))) *
      (if ∀ b : Fin m, levRep (q b) ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) then (Nat.card (LaI Xo c d) : c.F) ^ m else 0) =
      if q = fun b => Submodule.Quotient.mk ((d.pd : 𝓞 E) • x b) then (Nat.card (Fin m → LevQ Dw d.l₂) : c.F) else 0 := by
  rw [sum_char, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, card_cover d hd]
  simp only [funext_iff, eq_mk_iff d hd, forall_and]
  by_cases h1 : ∀ b, levRep (q b) ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) <;>
    by_cases h2 : ∀ b, levRep (q b) - (d.pd : 𝓞 E) • x b ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) <;>
    simp [h1, h2, mul_pow]
