-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.mellinConvergent_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:24.513974+00:00
-- url     : https://prove2.me/submissions/1380ba90-b0e6-4d62-9a8b-23163edcbdd8

import Mathlib
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate Asymptotics
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {J : ℝ → ℂ} (hJ : ContinuousOn J (Ioi 0)) {B : ℝ → ℝ} {V : ℝ}
    (hB : ∀ t : ℝ, 0 < t → ‖J t‖ ≤ V * B t) {w : ℂ}
    (hint : IntegrableOn (fun t : ℝ => t ^ (w.re - 1) * B t) (Ioi 0)) :
    MellinConvergent J w := by
  unfold MellinConvergent
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • J t) (Ioi 0) := by
    refine ContinuousOn.smul (f := fun t : ℝ => (t : ℂ) ^ (w - 1)) (g := J) (fun t ht => ?_) hJ
    exact (Complex.continuousAt_ofReal_cpow_const t (w - 1)
      (Or.inr (ne_of_gt (show (0 : ℝ) < t from ht)))).continuousWithinAt
  refine Integrable.mono' (hint.const_mul V) (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  calc t ^ (w.re - 1) * ‖J t‖ ≤ t ^ (w.re - 1) * (V * B t) :=
        mul_le_mul_of_nonneg_left (hB t ht) (Real.rpow_nonneg ht.le _)
    _ = V * (t ^ (w.re - 1) * B t) := by ring
end GroundTheory.Automorphic.GJGlobal
