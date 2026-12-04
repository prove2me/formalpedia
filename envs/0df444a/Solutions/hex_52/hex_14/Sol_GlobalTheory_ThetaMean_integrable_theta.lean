-- Prove2me | solution 1 for GlobalTheory.ThetaMean.integrable_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:04:41.631423+00:00
-- url     : https://prove2.me/submissions/e0f151b9-8bfb-4047-adcc-fec62c83bc91

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
import Theorems.hex_b7.hex_68.Thm_GlobalTheory_ThetaMean_leftInv_theta
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5a.hex_35.Thm_GlobalTheory_AutomorphicL2Unitary_aestronglyMeasurable_quotMeasure_iff_lift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaMean
variable {D : D7} {A B : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {χ χ' : (AE D)ˣ →* Circle}
variable {S T : HSp D} {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {f : WO S T → ℂ}
  (hω : IsWeilDatumO ψ S T χ χ' ω) (hf : IsThetaFunO ψ S T f)
include hω hf
variable {ν : Measure (GA D T)} [ν.IsHaarMeasure]
namespace GlobalTheory.ThetaMean
theorem _root_.solution (hT : ∃ K : Set (GA D T), IsCompact K ∧ ∀ h, ∃ γ ∈ GQ T, ∃ k ∈ K, h = γ * k) (g : GA D S) :
    Integrable (AutomorphicL2Unitary.descend (GQ T) fun h => thetaKO ω g h f) (autMeasure T ν) := by
  obtain ⟨K, hK, hc⟩ := hT
  have h1 : Continuous fun h => thetaKO ω g h f := (hω.om_cont f hf 0).comp (Continuous.prodMk_right g)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1.continuousOn
  refine Integrable.of_bound ?_ C (.of_forall fun q => ?_)
  · refine aestronglyMeasurable_quotMeasure_iff_lift.2 ?_
    rw [show lift (GQ T) (AutomorphicL2Unitary.descend (GQ T) fun h => thetaKO ω g h f) = _ from
      funext (leftInv_theta hω hf g).descend_mk]
    exact h1.measurable.aestronglyMeasurable
  · obtain ⟨γ, hγ, k, hk, e⟩ := hc q.out
    rw [AutomorphicL2Unitary.descend, e]
    exact (congrArg norm (leftInv_theta hω hf g γ hγ k)).trans_le (hC k hk)
end GlobalTheory.ThetaMean
