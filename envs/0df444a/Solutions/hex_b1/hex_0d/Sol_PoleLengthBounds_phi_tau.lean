-- Prove2me | solution 1 for PoleLengthBounds.phi_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:23.736845+00:00
-- url     : https://prove2.me/submissions/be4da773-dd0d-4a1a-86c9-f49b9404665c

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_d9.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenPiU
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Definitions.hex_e8.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGenerators
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds
theorem _root_.solution (hHS : HasseSmul) (hHV : HasseVan) (T k : ℕ) (hk : k < a0 D j T) (x : ↥(JKo G la k)) :
    phi G la hHS hHV T k (tau G la T k x) = psi G la hHS k x := by
  unfold phi
  rw [dif_pos hk, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have e : ((tau G la T k).quotKerEquivOfSurjective (tau_surj G la T k)).symm (tau G la T k x) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [e, Submodule.liftQ_apply]
end PoleLengthBounds
