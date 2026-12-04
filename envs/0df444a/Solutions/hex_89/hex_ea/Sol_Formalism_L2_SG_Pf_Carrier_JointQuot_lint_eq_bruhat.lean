-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.lint_eq_bruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:28.793912+00:00
-- url     : https://prove2.me/submissions/93ea8703-e198-4771-bd60-85a7d82ee4ab

import Mathlib
import Definitions.hex_10.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPf
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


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
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (μR ν : Measure X.B.I.Ginf) (S : Set X.B.I.Ginf) (hS0 : μR Sᶜ = 0)
    (b : X.B.I.Ginf → ℝ≥0∞) (hbm : Measurable b) (hb1 : ∀ x, ∫⁻ s, b (s * x) ∂μR = 1)
    (hν : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR ν) (f : X.B.I.Ginf → ℝ≥0∞) (hf : Measurable f)
    (hinv : ∀ s ∈ S, ∀ x, f (s * x) = f x) :
    ∫⁻ x, f x ∂ν = ∫⁻ x, b x * f x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
  rw [hν (fun x => b x * f x) (hbm.mul hf)]
  refine lintegral_congr fun x => ?_
  show f x = ∫⁻ s, b (s * x) * f (s * x) ∂μR
  have hS : ∀ᵐ s ∂μR, s ∈ S := by
    rw [ae_iff]
    exact hS0
  have h1 : ∫⁻ s, b (s * x) * f (s * x) ∂μR = ∫⁻ s, b (s * x) * f x ∂μR := by
    refine lintegral_congr_ae ?_
    filter_upwards [hS] with s hs
    rw [hinv s hs x]
  rw [h1, show ∫⁻ s, b (s * x) * f x ∂μR = (∫⁻ s, b (s * x) ∂μR) * f x from
    lintegral_mul_const _ (hbm.comp (measurable_mul_const x)), hb1, one_mul]
end Formalism.L2.SG.Pf.Carrier.JointQuot
