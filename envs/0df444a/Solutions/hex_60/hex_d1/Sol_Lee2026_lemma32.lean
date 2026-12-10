-- Prove2me | solution 1 for Lee2026.lemma32
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:30:47.753114+00:00
-- url     : https://prove2.me/submissions/2a438944-2f2f-4fa8-80d7-7a93e278cfa8

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hK : Convex ℝ K) {y ys w p g : F}
    {vk vs δ : ℝ} (hg : g ≠ 0) (hδ : 0 < δ) (hv : vk ≤ vs) (hys : ys ∈ K)
    (hw : w = y + ((vs + δ - vk) / ‖g‖ ^ 2) • g) (hp : IsNearest K w p)
    (hsup : vs - vk ≤ ⟪ys - y, g⟫) :
    ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (vs + δ - vk) / ‖g‖ ^ 2 *
      ((1 + corrRatio y w p ^ 2) * (vs - vk) - (1 - corrRatio y w p ^ 2) * δ) := by
  have h31 : ‖p - ys‖ ^ 2 ≤ ‖w - ys‖ ^ 2 - ‖w - p‖ ^ 2 := by
    have hne : Nonempty K := ⟨⟨p, hp.1⟩⟩
    have hinf : ‖w - p‖ = ⨅ q : K, ‖w - q‖ := by
      apply le_antisymm
      · exact le_ciInf (fun q => hp.2 q q.2)
      · have hb : BddBelow (Set.range fun q : K => ‖w - (q : F)‖) := ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
        exact ciInf_le hb (⟨p, hp.1⟩ : K)
    have hvi := (norm_eq_iInf_iff_real_inner_le_zero hK hp.1).1 hinf ys hys
    have e : w - ys = (w - p) - (ys - p) := by abel
    rw [norm_sub_rev p ys, e, norm_sub_sq_real (w - p) (ys - p)]
    nlinarith [hvi]
  set t := (vs + δ - vk) / ‖g‖ ^ 2 with ht_def
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have htg : t * ‖g‖ ^ 2 = vs + δ - vk := by rw [ht_def]; field_simp
  have hwy : w - y = t • g := by rw [hw]; abel
  have hnwy : ‖w - y‖ = t * ‖g‖ := by rw [hwy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hne : ‖w - y‖ ≠ 0 := by rw [hnwy]; positivity
  have hθ : corrRatio y w p ^ 2 * (t * (vs + δ - vk)) = ‖w - p‖ ^ 2 := by
    have : t * (vs + δ - vk) = ‖w - y‖ ^ 2 := by rw [hnwy, ← htg]; ring
    rw [this]; unfold corrRatio; rw [div_pow]; field_simp
  have hexp : ‖w - ys‖ ^ 2 = ‖y - ys‖ ^ 2 - 2 * t * ⟪ys - y, g⟫ + t * (vs + δ - vk) := by
    have e : w - ys = (y - ys) + t • g := by rw [← hwy]; abel
    have e2 : ⟪y - ys, g⟫ = -⟪ys - y, g⟫ := by rw [← inner_neg_left, neg_sub]
    rw [e, norm_add_sq_real, inner_smul_right, e2, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← htg]
    ring
  have hts : t * (vs - vk) ≤ t * ⟪ys - y, g⟫ := mul_le_mul_of_nonneg_left hsup ht.le
  nlinarith [hts, hθ, hexp, h31]


