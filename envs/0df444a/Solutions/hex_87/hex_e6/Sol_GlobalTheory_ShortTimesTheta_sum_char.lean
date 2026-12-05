-- Prove2me | solution 1 for GlobalTheory.ShortTimesTheta.sum_char
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:30.8414+00:00
-- url     : https://prove2.me/submissions/b4121f63-e69e-45ab-9158-3dd5dff4c487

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
import Theorems.hex_06.hex_cb.Thm_GlobalTheory_LevelPairing_zetaM_prim
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_MoreColumns_char_sum
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_MoreColumns_zpow_sum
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
theorem solution [inst : Fintype (ConjQ Dw l)] (c : Coeff l) {m : ℕ} (u v : Fin m → Dw.La) :
    ∑ x : Fin m → ConjQ Dw l, zetaM c ^ (-pairL (l := l) (fun b => qRep (x b)) u) *
        zetaM c ^ pairL (l := l) (fun b => qRep (x b)) v =
      if ∀ b, v b - u b ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) then (Nat.card (ConjQ Dw l) : c.F) ^ m else 0 := by
  have hM : 0 < l.M := by have := l.three_le; omega
  have hz := LevelPairing.zetaM_prim c
  have h0 : zetaM c ≠ 0 := hz.ne_zero hM.ne'
  have h1 : ∀ x : Fin m → ConjQ Dw l, zetaM c ^ (-pairL (l := l) (fun b => qRep (x b)) u) *
        zetaM c ^ pairL (l := l) (fun b => qRep (x b)) v =
      ∏ b, zetaM c ^ Dw.EF (qRep (x b)) (cSep l • (v b - u b)) := fun x => by
    rw [← zpow_add₀ h0, ← MoreColumns.zpow_sum h0]
    congr 1
    simp only [pairL, smul_sub, map_sub, Finset.sum_sub_distrib]
    ring
  have h2 : ∀ w : Dw.La, ∑ a : ConjQ Dw l, zetaM c ^ Dw.EF (qRep a) (cSep l • w) =
      if w ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) then (Nat.card (ConjQ Dw l) : c.F) else 0 := fun w =>
    @MoreColumns.char_sum E _ _ _ H Dw l.M hM l.Mb l.prod l.coprime c.F _ _ hz inst w
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun b (a : ConjQ Dw l) => zetaM c ^ Dw.EF (qRep a) (cSep l • (v b - u b)))]
  simp only [h2]
  rw [Finset.prod_ite_zero]
  simp
