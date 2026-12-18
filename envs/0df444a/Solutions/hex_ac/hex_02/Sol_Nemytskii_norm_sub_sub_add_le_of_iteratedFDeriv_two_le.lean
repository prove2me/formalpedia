-- Prove2me | solution 1 for Nemytskii.norm_sub_sub_add_le_of_iteratedFDeriv_two_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-17T22:08:31.274535+00:00
-- url     : https://prove2.me/submissions/a44dfeb0-199d-4715-9f9b-86ab4a24575d

import Mathlib
import Theorems.hex_07.hex_14.Thm_Nemytskii_norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open Metric Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

/-!
# SUP f36a28cd helper: mixed second differences
-/


namespace Nemytskii

theorem norm_sub_sub_add_le_of_iteratedFDeriv_two_le_aux {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set P} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {Φ : P × E → F} (hΦ : ContDiffOn ℝ 2 Φ (S ×ˢ B)) {M : ℝ}
    (hM : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 Φ w‖ ≤ M) {p p' : P} (hp : p ∈ S) (hp' : p' ∈ S)
    {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) :
    ‖Φ (p', b') - Φ (p', b) - Φ (p, b') + Φ (p, b)‖ ≤ M * ‖p' - p‖ * ‖b' - b‖ := by
  have hO : IsOpen (S ×ˢ B) := hS.prod hB
  have hOc : Convex ℝ (S ×ˢ B) := hSc.prod hBc
  have hd : ∀ w ∈ S ×ˢ B, DifferentiableAt ℝ Φ w := fun w hw =>
    ((hΦ.differentiableOn (by norm_num)) w hw).differentiableAt (hO.mem_nhds hw)
  have hm : ∀ u ∈ B, HasFDerivAt (fun u => Φ (p', u) - Φ (p, u))
      ((fderiv ℝ Φ (p', u) - fderiv ℝ Φ (p, u)).comp (ContinuousLinearMap.inr ℝ P E)) u := by
    intro u hu
    have h1 : HasFDerivAt (fun u => Φ (p', u))
        ((fderiv ℝ Φ (p', u)).comp (ContinuousLinearMap.inr ℝ P E)) u :=
      (hd (p', u) ⟨hp', hu⟩).hasFDerivAt.comp u (hasFDerivAt_prodMk_right p' u)
    have h2 : HasFDerivAt (fun u => Φ (p, u))
        ((fderiv ℝ Φ (p, u)).comp (ContinuousLinearMap.inr ℝ P E)) u :=
      (hd (p, u) ⟨hp, hu⟩).hasFDerivAt.comp u (hasFDerivAt_prodMk_right p u)
    rw [ContinuousLinearMap.sub_comp]
    exact h1.sub h2
  have hmb : ∀ u ∈ B, ‖(fderiv ℝ Φ (p', u) - fderiv ℝ Φ (p, u)).comp
      (ContinuousLinearMap.inr ℝ P E)‖ ≤ M * ‖p' - p‖ := by
    intro u hu
    have hl := (norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le hO hOc hΦ hM
      (show (p, u) ∈ S ×ˢ B from ⟨hp, hu⟩) (show (p', u) ∈ S ×ˢ B from ⟨hp', hu⟩)).1
    have hn : ‖(p', u) - (p, u)‖ = ‖p' - p‖ := by
      simp [Prod.norm_def]
    rw [hn] at hl
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hl (ContinuousLinearMap.norm_inr_le_one ℝ P E) (norm_nonneg _)
      (le_trans (norm_nonneg _) hl)).trans (le_of_eq (mul_one _))
  have := hBc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (hm u hu).hasFDerivWithinAt) hmb hb hb'
  calc _ = ‖(Φ (p', b') - Φ (p, b')) - (Φ (p', b) - Φ (p, b))‖ := by congr 1; abel
    _ ≤ _ := this

end Nemytskii

open Nemytskii

theorem solution {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set P} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {Φ : P × E → F} (hΦ : ContDiffOn ℝ 2 Φ (S ×ˢ B)) {M : ℝ}
    (hM : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 Φ w‖ ≤ M) {p p' : P} (hp : p ∈ S) (hp' : p' ∈ S)
    {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) :
    ‖Φ (p', b') - Φ (p', b) - Φ (p, b') + Φ (p, b)‖ ≤ M * ‖p' - p‖ * ‖b' - b‖ :=
  by apply Nemytskii.norm_sub_sub_add_le_of_iteratedFDeriv_two_le_aux <;> assumption
