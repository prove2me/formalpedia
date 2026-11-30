-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.P_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:03:17.239052+00:00
-- url     : https://prove2.me/submissions/3c9ccaac-a343-491e-bc92-9d5c341a2cb0

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
open Matrix Metric GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
theorem _root_.solution {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : LogPeriods n a g Λ)
    {w : Fin n → ℂ} (hw : w ∈ logCover L.a_le) : Function.Injective (L.P w) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply L.unimod.1
  refine LinearMap.ext fun y => ?_
  have := L.im w hw x y
  rw [hx] at this
  simp only [zero_dotProduct, Complex.zero_im] at this
  simp only [map_zero, LinearMap.zero_apply]
  exact_mod_cast this.symm
end GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
