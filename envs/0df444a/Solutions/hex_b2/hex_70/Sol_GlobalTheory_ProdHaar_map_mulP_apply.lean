-- Prove2me | solution 1 for GlobalTheory.ProdHaar.map_mulP_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:19:14.477842+00:00
-- url     : https://prove2.me/submissions/a0b04216-55f2-4033-912a-1835ba5dd692

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_59.hex_53.Thm_GlobalTheory_ProdHaar_continuous_mulP
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI
variable {m : ℕ}
namespace GlobalTheory.ProdHaar
theorem _root_.solution (μ ν : Measure (MtM m)) [SFinite ν] {B : Set (MtM m)} (hB : MeasurableSet B) :
    ((μ.prod ν).map mulP) B = ∫⁻ h, ν (lmulQ (Matrix.of h) ⁻¹' B) ∂μ := by
  rw [Measure.map_apply continuous_mulP.measurable hB, Measure.prod_apply (continuous_mulP.measurable hB)]
  rfl
end GlobalTheory.ProdHaar
