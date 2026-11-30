-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.iteratedDeriv_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:33.661419+00:00
-- url     : https://prove2.me/submissions/47f8bad0-2a5c-440c-894f-7a02549da798

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
import Theorems.hex_90.hex_51.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_iterate_dirDeriv
import Theorems.hex_d1.hex_ac.Thm_GlobalTheory_CompanionTheory_Loj_continuous_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ∀ y ∈ U, AnalyticAt ℂ g y) (y v : E) (k : ℕ) :
    ∀ z : ℂ, y + z • v ∈ U →
      iteratedDeriv k (fun ζ : ℂ => g (y + ζ • v)) z = ((dirDeriv v)^[k] g) (y + z • v) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hev : ∀ᶠ ζ in 𝓝 z, y + ζ • v ∈ U :=
      (continuous_line y v).continuousAt.eventually_mem (hU.mem_nhds hz)
    have e : iteratedDeriv k (fun ζ : ℂ => g (y + ζ • v)) =ᶠ[𝓝 z]
        fun ζ => ((dirDeriv v)^[k] g) (y + ζ • v) := by
      filter_upwards [hev] with ζ hζ using ih ζ hζ
    rw [iteratedDeriv_succ, e.deriv_eq, Function.iterate_succ_apply']
    have hd : HasFDerivAt ((dirDeriv v)^[k] g) (fderiv ℂ ((dirDeriv v)^[k] g) (y + z • v))
        (y + z • v) := (analyticAt_iterate_dirDeriv v (hg _ hz) k).differentiableAt.hasFDerivAt
    have hl : HasDerivAt (fun ζ : ℂ => y + ζ • v) v z := by
      simpa using ((hasDerivAt_id z).smul_const v).const_add y
    exact (hd.comp_hasDerivAt z hl).deriv
end GlobalTheory.CompanionTheory.Loj
