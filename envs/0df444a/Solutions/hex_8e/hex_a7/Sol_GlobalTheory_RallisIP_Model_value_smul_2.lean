-- Prove2me | solution 2 for GlobalTheory.RallisIP.Model.value_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:19.669611+00:00
-- url     : https://prove2.me/submissions/39cd1942-0621-48c8-89a4-ad837c7988d6

import Mathlib
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsTraceClassOfRankZero
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PeterssonLiftSmulMeasure
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_RallisIP_Model_petersson_smul_measure
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_AutomorphicL2Unitary_quotMeasure_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp GlobalTheory.MixModel
open GlobalTheory.Mem.Th (InfF CptF)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (delta swSec sZero IsKFinVec ThetaClause DoublingIso)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RallisIP GlobalTheory.RallisIP.Model
variable {D : D7} {A B : HSp D}
namespace GlobalTheory.RallisIP.Model
theorem _root_.solution (mH : Measure (GA D B)) {c : ℝ≥0} (hc : c ≠ 0) (φ φ' : GA D B → ℂ) :
    (((autMeasure B (c • mH)).real Set.univ : ℝ) : ℂ)⁻¹ * petersson B (c • mH) φ φ' =
      (((autMeasure B mH).real Set.univ : ℝ) : ℂ)⁻¹ * petersson B mH φ φ' := by
  have e : autMeasure B (c • mH) = c • autMeasure B mH := quotMeasure_smul (c : ℝ≥0∞)
  have h : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [petersson_smul_measure, e, measureReal_nnreal_smul_apply]
  push_cast
  field_simp
end GlobalTheory.RallisIP.Model
