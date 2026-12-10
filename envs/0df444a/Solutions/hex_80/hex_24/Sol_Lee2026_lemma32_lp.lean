-- Prove2me | solution 1 for Lee2026.lemma32_lp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:13:40.275659+00:00
-- url     : https://prove2.me/submissions/b4cddc38-1514-45c7-97bf-0be40fba1049

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) {K Cs : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {y ys w p : EuclideanSpace ℝ (Fin d)} {xb : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ Cs) (hys : ys ∈ K)
    (hmax : ∀ u ∈ Cs, dualFun X0 hX0 c E h u ≤ dualFun X0 hX0 c E h ys)
    (hxb : xb ∈ X0) (hmin : ∀ x ∈ X0, ⟪c, xb⟫ - ⟪y, E xb⟫ ≤ ⟪c, x⟫ - ⟪y, E x⟫)
    (hg : h - E xb ≠ 0)
    (hw : w = y + ((dualFun X0 hX0 c E h ys + δ - dualFun X0 hX0 c E h y) / ‖h - E xb‖ ^ 2) • (h - E xb))
    (hp : IsNearest K w p) :
    ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (dualFun X0 hX0 c E h ys + δ - dualFun X0 hX0 c E h y) / ‖h - E xb‖ ^ 2 *
      ((1 + corrRatio y w p ^ 2) * (dualFun X0 hX0 c E h ys - dualFun X0 hX0 c E h y) - (1 - corrRatio y w p ^ 2) * δ) := by
  have L32 : ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ K → ∀ {y ys w p g : EuclideanSpace ℝ (Fin d)} {vk vs δ : ℝ}, g ≠ 0 → 0 < δ → vk ≤ vs →
      ys ∈ K → w = y + ((vs + δ - vk) / ‖g‖ ^ 2) • g → IsNearest K w p → vs - vk ≤ ⟪ys - y, g⟫ →
      ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (vs + δ - vk) / ‖g‖ ^ 2 *
        ((1 + corrRatio y w p ^ 2) * (vs - vk) - (1 - corrRatio y w p ^ 2) * δ) := by
    intro K hK y ys w p g vk vs δ hg hδ hv hys hw hp hsup
    have h31 : ‖p - ys‖ ^ 2 ≤ ‖w - ys‖ ^ 2 - ‖w - p‖ ^ 2 := by
      have hne : Nonempty K := ⟨⟨p, hp.1⟩⟩
      have hinf : ‖w - p‖ = ⨅ q : K, ‖w - q‖ := by
        apply le_antisymm
        · exact le_ciInf (fun q => hp.2 q q.2)
        · have hb : BddBelow (Set.range fun q : K => ‖w - (q : EuclideanSpace ℝ (Fin d))‖) := ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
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
  have hsg : dualFun X0 hX0 c E h ys ≤ dualFun X0 hX0 c E h y + ⟪ys - y, h - E xb⟫ := by
    have h1 : X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪ys, E x⟫) ≤ ⟪c, xb⟫ - ⟪ys, E xb⟫ :=
      Finset.inf'_le (fun x => ⟪c, x⟫ - ⟪ys, E x⟫) hxb
    have h2 : X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪y, E x⟫) = ⟪c, xb⟫ - ⟪y, E xb⟫ :=
      le_antisymm (Finset.inf'_le (fun x => ⟪c, x⟫ - ⟪y, E x⟫) hxb) (Finset.le_inf' _ _ hmin)
    unfold dualFun
    rw [h2]
    have e : ⟪ys - y, h - E xb⟫ = ⟪ys, h⟫ - ⟪ys, E xb⟫ - ⟪y, h⟫ + ⟪y, E xb⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [e]; linarith
  have hv := hmax y hy
  exact L32 hK hg hδ hv hys hw hp (by linarith)


