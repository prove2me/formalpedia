-- Prove2me | solution 1 for Formalism.IndefR.Eqv.norm_weilRepresentation_thetaFunction_preserved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:39.978591+00:00
-- url     : https://prove2.me/submissions/a51c8af6-e0d2-41f8-982e-c04de6da46e8

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hω : IsWeilDatumO ψ S T χS χT om) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) (p : GA D S × GA D T)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) : nrm2 μ 𝓕 (om p f) = nrm2 μ 𝓕 f := by
  unfold nrm2
  have hu := hω.om_unit μ 𝓕 hμ h𝓕 p f hf
  simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hu
  have c1 : Continuous fun w => ‖om p f w‖ ^ 2 := (hω.om_pres p f hf).cont.norm.pow 2
  have c2 : Continuous fun w => ‖f w‖ ^ 2 := hf.cont.norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun w => ‖om p f w‖ ^ 2)
      (Filter.Eventually.of_forall fun _ => by positivity) c1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun w => ‖f w‖ ^ 2)
      (Filter.Eventually.of_forall fun _ => by positivity) c2.aestronglyMeasurable, hu]
end Formalism.IndefR.Eqv
