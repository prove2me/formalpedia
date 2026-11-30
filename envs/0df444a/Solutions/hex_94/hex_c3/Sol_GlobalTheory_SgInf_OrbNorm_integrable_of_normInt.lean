-- Prove2me | solution 1 for GlobalTheory.SgInf.OrbNorm.integrable_of_normInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:14:40.01429+00:00
-- url     : https://prove2.me/submissions/3b832291-07c3-4d32-a05a-8a465f282a8b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_8c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialPropernessStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegular
import Theorems.hex_c9.hex_8a.Thm_GlobalTheory_SgInf_OrbNorm_continuous_opn
import Theorems.hex_ff.hex_34.Thm_GlobalTheory_SgGrowth_continuous_opn
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_SgInf_FrameBound_continuous_opn
import Theorems.hex_97.hex_56.Thm_GlobalTheory_SgInf_OpNormU_continuous_opn
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbNorm
namespace GlobalTheory.SgInf.OrbNorm
theorem _root_.solution {k r : ℕ} {μ : Measure (Mt k r)} {A : ℝ} (h : normInt μ A < ⊤) :
    Integrable (fun x : Mt k r => opn (Matrix.of x) ^ (-A)) μ := by
  have hm : Measurable (fun x : Mt k r => opn (Matrix.of x) ^ (-A)) :=
    ((continuous_opn.comp (continuous_id : Continuous (fun x : Mt k r => (Matrix.of x : Mat k r)))).measurable).pow_const _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (opn_nonneg _) _)]
  exact h
end GlobalTheory.SgInf.OrbNorm
