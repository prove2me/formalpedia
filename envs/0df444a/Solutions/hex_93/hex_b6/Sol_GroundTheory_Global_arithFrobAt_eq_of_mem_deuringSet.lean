-- Prove2me | solution 1 for GroundTheory.Global.arithFrobAt_eq_of_mem_deuringSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:47.907281+00:00
-- url     : https://prove2.me/submissions/60e6eab7-ed18-4535-839c-702a1751f9c3

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Theorems.hex_b0.hex_57.Thm_GroundTheory_Global_restrictScalars_galFixedZpowers
import Theorems.hex_d8.hex_29.Thm_GroundTheory_Global_arithFrobAt_eq_of_isArithFrobAt
import Theorems.hex_1b.hex_f4.Thm_GroundTheory_Global_isArithFrobAt_restrictScalars_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K))
    {u : HeightOneSpectrum (𝓞 (fixedField (Subgroup.zpowers σ)))} (hu : u ∈ deuringSet σ)
    (w : HeightOneSpectrum (𝓞 L)) [hw : w.asIdeal.LiesOver u.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ := by
  obtain ⟨he, hF⟩ := hu.2 w hw
  refine ⟨he, arithFrobAt_eq_of_isArithFrobAt w he ?_⟩
  have hf : (w.asIdeal.under (𝓞 (fixedField (Subgroup.zpowers σ)))).inertiaDeg (𝓞 K) = 1 := by
    rw [← hw.over]
    exact hu.1
  have h0 := IsArithFrobAt.arithFrobAt (𝓞 (fixedField (Subgroup.zpowers σ)))
    Gal(L/fixedField (Subgroup.zpowers σ)) w.asIdeal
  rw [hF] at h0
  have h := (isArithFrobAt_restrictScalars_iff (fixedField (Subgroup.zpowers σ)) w hf
    (galFixedZpowers σ)).2 h0
  rwa [restrictScalars_galFixedZpowers] at h
end GroundTheory.Global
