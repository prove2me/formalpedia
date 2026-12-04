-- Prove2me | solution 1 for Formalism.L2.S.Pv.ConvG.K_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:54.325921+00:00
-- url     : https://prove2.me/submissions/51272203-f425-47b8-980b-9a535166467d

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGGlob
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
import Theorems.hex_4c.hex_b9.Thm_Formalism_L2_S_Pv_ConvG_measurable_hv
import Theorems.hex_52.hex_51.Thm_Formalism_L2_S_Pv_ConvG_Kv_eq
import Theorems.hex_a2.hex_11.Thm_Formalism_L2_S_Pv_ConvG_H_eq
import Theorems.hex_dc.hex_9b.Thm_Formalism_L2_SG_Pf_WuDec_enorm_Wu
import Theorems.hex_ff.hex_18.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_tens
import Theorems.hex_1f.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_lintegral_pi_prod
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.ConvG
theorem _root_.solution (w : D.what₂.Word) (z : X.B.I.Ginf) :
    ‖X.Wu w z‖ₑ * ∫⁻ y, ‖⟪X.B.σs z (X.B.tens X.B.w), X.B.σs y (X.B.tens X.B.w)⟫_ℂ‖ₑ * ‖X.Wu w y‖ₑ
        ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = ∏ v, Kv X w v (z v) := by
  have hmu : Formalism.L2.SG.ProjRows.muInf X.B.I = Measure.pi fun v => Formalism.REAL.muG (X.B.I.ε v) := rfl
  have hm : ∀ v, Measurable (fun b => hv X v (z v) b w) := by
    intro v
    have h := measurable_hv X w v
    exact h.comp (measurable_const.prodMk measurable_id)
  simp_rw [H_eq X w z]
  rw [hmu, Formalism.L2.SG.RealObj.InfCut.ProductExactness.PiM.lintegral_pi_prod _ (fun v b => hv X v (z v) b w) hm,
    Formalism.L2.SG.Pf.WuDec.enorm_Wu, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => (Kv_eq X w v (z v)).symm
end Formalism.L2.S.Pv.ConvG
