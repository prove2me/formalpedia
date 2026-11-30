-- Prove2me | solution 1 for LevelTowerAlt.gram_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:43.503465+00:00
-- url     : https://prove2.me/submissions/ae0fb8c7-a847-4619-bf85-da47731b0948

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_e5.hex_0e.Thm_LevelTowerAlt_conj_of_real
import Theorems.hex_df.hex_9f.Thm_LevelTowerAlt_imB_apply
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P
import Theorems.hex_60.hex_94.Thm_LevelTowerAlt_ip_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (s : 𝓞 E →+* ℂ) {v w : Λ} (hv : v ∈ I)
    (hw : w ∈ I) :
    R.ip (proj R.B ((starRingEnd ℂ).comp s) (R.P v)) (proj R.B ((starRingEnd ℂ).comp s) (R.P w)) =
      conj (R.ip (proj R.B s (R.P v)) (proj R.B s (R.P w))) := by
  refine conj_of_real (h := fun t => R.ip (proj R.B t (R.P v)) (proj R.B t (R.P w))) (fun a => ?_) s
  rw [← ip_act, ← R.act, ← imB_apply, imB_P, hI _ (I.smul_mem a hw) _ hv, Int.cast_zero]
end LevelTowerAlt
