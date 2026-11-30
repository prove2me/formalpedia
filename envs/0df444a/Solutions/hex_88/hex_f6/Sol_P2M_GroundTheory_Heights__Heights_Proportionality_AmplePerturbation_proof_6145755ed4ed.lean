-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_proof_6145755ed4ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:41.794775+00:00
-- url     : https://prove2.me/submissions/964fb059-d623-413b-af42-8012d08326f8

import Mathlib
import Definitions.hex_3f.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_Statements
import Definitions.hex_40.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_PAmplePerturbation
import Theorems.hex_44.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Proportionality
namespace GroundTheory.Heights₂.Heights.Proportionality
namespace AmplePerturbation
theorem _root_.solution : AmplePerturbation.Statement := by
  classical
  intro V _ _ D I L hyp H b
  obtain ⟨hD, -, hpos⟩ := hyp
  set j : Fin D := ⟨0, hD⟩ with hj
  set c : V := (2 : ℝ) • H + b with hc
  set x : Fin D → V := Function.update (fun _ => L) j c with hx
  set y : Fin D → V := Function.update (fun _ => H) j 0 with hy
  have hupd : ∀ ε : ℝ, Function.update (fun _ => L + ε • H) j c = fun i => x i + ε • y i := by
    intro ε; ext i
    by_cases hi : i = j
    · subst hi; simp [hx, hy]
    · simp [hx, hy, Function.update_of_ne hi]
  have hG : ∀ ε : ℝ, I (Function.update (fun _ => L + ε • H) j (ε • c)) =
      ε * I (fun i => x i + ε • y i) := by
    intro ε
    rw [I.map_update_smul, smul_eq_mul, hupd]
  let φ : ℝ → ℝ := fun ε => I (fun i => L + ε • H) - (D : ℝ) * (ε * I (fun i => x i + ε • y i))
  have hφc : Continuous φ := by
    have h1 := AmplePerturbation.continuous_line I (fun _ => L) (fun _ => H)
    have h2 := AmplePerturbation.continuous_line I x y
    exact h1.sub (continuous_const.mul (continuous_id.mul h2))
  have hφ0 : 0 < φ 0 := by simp [φ, hpos]
  have hev : ∀ᶠ ε in nhds (0 : ℝ), 0 < φ ε :=
    (hφc.tendsto 0).eventually (lt_mem_nhds hφ0)
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have hd : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hεδ
  have := hδφ hd
  simp only [φ] at this
  rw [hG]
  linarith
end AmplePerturbation
end GroundTheory.Heights₂.Heights.Proportionality
