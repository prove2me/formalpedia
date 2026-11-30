-- Prove2me | solution 1 for LevelTowerAlt.ip_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:13.001503+00:00
-- url     : https://prove2.me/submissions/0cbf3de6-288c-4114-9d7f-a420dd64d440

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_03.hex_aa.Thm_LevelTowerAlt_act_apply
import Theorems.hex_83.hex_7e.Thm_LevelTowerAlt_sum_proj
import Theorems.hex_8e.hex_66.Thm_LevelTowerAlt_proj_mem
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_68.hex_8b.Thm_LevelTowerAlt_ip_orth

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
theorem _root_.solution (a : 𝓞 E) (x y : Fin g → ℂ) :
    R.ip x (R.B a y) = ∑ s : 𝓞 E →+* ℂ, s a * R.ip (proj R.B s x) (proj R.B s y) := by
  conv_lhs => rw [← sum_proj R.B x, act_apply R.B a y]
  rw [ip_sum_left]
  simp_rw [ip_sum_right, ip_smul_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · intro u _ hut
    rw [ip_orth R (Ne.symm hut) (proj_mem _ t x) (proj_mem _ u y), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h
end LevelTowerAlt
