-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.Model.formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:34.390459+00:00
-- url     : https://prove2.me/submissions/973c8efd-38d9-4d59-b7cb-2f30ff8d35f5

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_SiegelFormula_Model_range_of_two_mul_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}
namespace GlobalTheory.SiegelFormula.Model
theorem _root_.solution (H : GlobalTheory.Published.WeilSiegelFormulaUnitary) {A B : HSp D} (m : Measure (GA D B)) [m.IsHaarMeasure]
    (hA : 1 ≤ A.rank) (h : 2 * A.rank < B.rank) {ψ χ ω f} (hω : IsWeilDatumO ψ (dblSp A) B 1 χ ω)
    (hf : IsThetaFunO ψ (dblSp A) B f) {ν 𝓖} (hν : IsCovolOne (ratL B A) ν 𝓖) (g : GA D (dblSp A)) :
    EisConv A (swSection A B ν 𝓖 ω f) g ∧ eis A (swSection A B ν 𝓖 ω f) g = GlobalTheory.ThetaMean.thetaMean ω m f g :=
  (((H D A B m inferInstance hA (.inr (range_of_two_mul_lt h))).2 ψ χ ω hω f hf).2 h ν 𝓖 hν).2 g
end GlobalTheory.SiegelFormula.Model
