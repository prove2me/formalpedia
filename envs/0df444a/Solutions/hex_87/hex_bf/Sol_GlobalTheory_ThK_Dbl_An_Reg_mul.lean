-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.Reg.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:33.099373+00:00
-- url     : https://prove2.me/submissions/a78cf468-6f24-42d8-974d-8ea9d7745fed

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
import Theorems.hex_aa.hex_16.Thm_GlobalTheory_ThK_Dbl_An_Reg_eventually
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
namespace GlobalTheory.ThK.Dbl.An
namespace Reg
theorem _root_.solution (h1 : ∀ x, 1 ≤ h x) (a : Reg h g s₀) {c : ℂ → ℂ} (hc : AnalyticAt ℂ c s₀) {u : X → X} (hu : Continuous u) {b : ℝ}
    (hb : ∀ x, h (u x) ≤ b * h x) : Reg h (fun s x => c s * g s (u x)) s₀ := by
  obtain ⟨S, hS, a⟩ := a
  have e : ∀ᶠ s in 𝓝 s₀, ‖c s‖ < ‖c s₀‖ + 1 := hc.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨_, inter_mem hS (hc.eventually_analyticAt.and e), fun x => DifferentiableOn.mul
    (fun s hs => hs.2.1.differentiableAt.differentiableWithinAt) ((a.hol (u x)).mono Set.inter_subset_left),
    ContinuousOn.mul (fun y hy => (hy.1.2.1.continuousAt.comp continuous_fst.continuousAt).continuousWithinAt)
      (a.cont.comp (f := fun y : ℂ × X => (y.1, u y.2)) (by fun_prop) fun y hy => ⟨hy.1.1, trivial⟩), ?_⟩
  obtain ⟨C, N, hC⟩ := a.grow
  refine ⟨(‖c s₀‖ + 1) * (max C 0 * b ^ N), N, fun s hs x => ?_⟩
  have h0 := zero_le_one.trans (h1 (u x))
  rw [norm_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul hs.2.2.le ((hC s hs.1 _).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ h0 (hb x) N) (pow_nonneg h0 _)
    (le_max_right _ _))) (norm_nonneg _) (by positivity)
end Reg
end GlobalTheory.ThK.Dbl.An
