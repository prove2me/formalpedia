-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:21.450133+00:00
-- url     : https://prove2.me/submissions/492c992c-b5e5-4550-b7ef-d2e7fa52c44c

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Theorems.hex_c2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_mk_e4b71822dd5b
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}
variable [V.IsPrime]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
theorem _root_.solution {J I : ∀ k, Finset (ι k)} (h : KH.cellMon F J ≤ KH.cellMon F I)
    (hI : KH.cellMon F I ≤ V.primeCompl) (x : LocalizedModule (KH.cellMon F J) (MRingOver F ι ⧸ V)) :
    toFrac _ hI (KH.cellRes F (MRingOver F ι ⧸ V) J I x) = toFrac _ (h.trans hI) x := by
  induction x using LocalizedModule.induction_on with
  | h m t => rw [GenTwistGenerated.cellRes_mk h, toFrac_mk, toFrac_mk]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
