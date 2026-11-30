-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Proportionality_AmplePerturbation_continuous_line_e6fc808a5ce1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:08:18.353734+00:00
-- url     : https://prove2.me/submissions/9e07de05-ddf7-4544-8c68-ad9a25691113

import Mathlib
import Definitions.hex_3f.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_Statements
import Definitions.hex_40.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Proportionality_PAmplePerturbation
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
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℝ V] {D : ℕ}
    (I : MultilinearMap ℝ (fun _ : Fin D => V) ℝ) (x y : Fin D → V) :
    Continuous fun ε : ℝ => I (fun i => x i + ε • y i) := by
  classical
  have h : ∀ ε : ℝ, I (fun i => x i + ε • y i) =
      ∑ s : Finset (Fin D), (∏ i, (if i ∈ s then ε else 1)) * I (s.piecewise y x) := by
    intro ε
    have e1 : (fun i => x i + ε • y i) = (fun i => ε • y i) + x := by
      ext i; simp [add_comm]
    rw [e1, I.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : s.piecewise (fun i => ε • y i) x =
        fun i => (if i ∈ s then ε else 1) • s.piecewise y x i := by
      ext i; by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [e2, I.map_smul_univ, smul_eq_mul]
  have hf : (fun ε : ℝ => I (fun i => x i + ε • y i)) = fun ε : ℝ =>
      ∑ s : Finset (Fin D), (∏ i, (if i ∈ s then ε else 1)) * I (s.piecewise y x) := funext h
  rw [hf]
  refine continuous_finsetSum _ fun s _ => (continuous_finsetProd _ fun i _ => ?_).mul
    continuous_const
  by_cases hi : i ∈ s <;> simp [hi, continuous_id', continuous_const]
end AmplePerturbation
end GroundTheory.Heights₂.Heights.Proportionality
