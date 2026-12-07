-- Prove2me | solution 1 for DCAExtrap.eq_26_27
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:49:59.025485+00:00
-- url     : https://prove2.me/submissions/a4be33dd-a1a1-418f-a548-309f8b46790b

import Mathlib
import Definitions.hex_ff.hex_8b.Def_DCAExtrap_Assumption1
import Definitions.hex_3c.hex_73.Def_DCAExtrap_IsDCAeRun
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff

open scoped InnerProductSpace
open Filter Topology DCAExtrap NonconvexSplitting.Shared

namespace DCAExtrapEq2627

lemma slope_ge {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * c ≤ γ t - γ 0) : c ≤ D := by
  have ht := hγ.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [le_inv_mul_iff₀ htm.1]
  exact h t htm

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hψ : HasFDerivAt ψ ψ' y) (d : E) :
    HasDerivAt (fun t : ℝ => ψ (y + t • d)) (ψ' d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have h2 : HasFDerivAt ψ ψ' (y + (0 : ℝ) • d) := by simpa using hψ
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (y d : E) : ⟪gradient φ y, d⟫_ℝ = fderiv ℝ φ y d := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma grad_eq_of_subgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x ξ : E} (hd : DifferentiableAt ℝ h x)
    (hξ : ∀ y, h x + ⟪ξ, y - x⟫_ℝ ≤ h y) : ξ = gradient h x := by
  have key : ∀ d, ⟪ξ, d⟫_ℝ ≤ ⟪gradient h x, d⟫_ℝ := by
    intro d
    rw [inner_grad]
    refine slope_ge (γ := fun t => h (x + t • d)) (line_deriv hd.hasFDerivAt d) ?_
    intro t _
    have := hξ (x + t • d)
    simp only [add_sub_cancel_left, inner_smul_right, zero_smul, add_zero] at this ⊢
    linarith
  have := key (ξ - gradient h x)
  rw [← sub_nonpos, ← inner_sub_left, real_inner_self_nonpos] at this
  exact sub_eq_zero.mp this

end DCAExtrapEq2627

open DCAExtrapEq2627 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : DCAExtrap.Assumption1 f g h φ L l) (hrun : DCAExtrap.IsDCAeRun f g h φ L l δ x β ξ)
    (hh : Differentiable ℝ h) (k : ℕ) :
    L • gradient φ (DCAExtrap.extrap x β k) - gradient f (DCAExtrap.extrap x β k) +
        gradient h (x k) - L • gradient φ (x (k + 1)) ∈
        DCAExtrap.convexSubdiff g (x (k + 1)) ∧
      L • (gradient φ (DCAExtrap.extrap x β k) - gradient φ (x (k + 1))) +
          gradient f (x (k + 1)) - gradient f (DCAExtrap.extrap x β k) + gradient h (x k) -
          gradient h (x (k + 1)) ∈
        NonconvexSplitting.Shared.LimitingSubdiff (DCAExtrap.objF f g h) (x (k + 1)) := by
  set y := extrap x β k with hy
  set xp := x (k + 1) with hxp
  set v := L • gradient φ y - gradient f y + ξ k with hv
  have hmin := hrun.isMin k
  rw [← hy] at hmin
  have hfd : Differentiable ℝ f := hA1.f_contDiff.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  obtain ⟨hgbot, ⟨u0, hu0⟩, -, hgconv⟩ := hA1.g_properClosedConvex
  have hξ : ξ k = gradient h (x k) := grad_eq_of_subgrad (hh _) (fun z => by
    have := (hrun.ξ_mem k).2 z
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at this)
  obtain ⟨b0, hb0⟩ : ∃ b : ℝ, g u0 = b := ⟨(g u0).toReal, (EReal.coe_toReal hu0 (hgbot _)).symm⟩
  have hgxp : g xp ≠ ⊤ := by
    have hm0 := isMinOn_iff.mp hmin u0 (Set.mem_univ _)
    simp only [objG] at hm0
    rw [← hxp] at hm0
    intro htop
    rw [htop, hb0] at hm0
    rw [EReal.coe_add_top, EReal.top_sub_coe] at hm0
    rw [← EReal.coe_add, ← EReal.coe_sub] at hm0
    exact EReal.coe_ne_top _ (top_le_iff.mp hm0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g xp = a := ⟨(g xp).toReal, (EReal.coe_toReal hgxp (hgbot _)).symm⟩
  -- optimality of the subproblem along segments
  have h26 : ∀ z, ((a + ⟪v - L • gradient φ xp, z - xp⟫_ℝ : ℝ) : EReal) ≤ g z := by
    intro z
    by_cases hgz : g z = ⊤
    · simp [hgz]
    obtain ⟨b, hb⟩ : ∃ b : ℝ, g z = b := ⟨(g z).toReal, (EReal.coe_toReal hgz (hgbot _)).symm⟩
    have hA : a - b + ⟪v, z - xp⟫_ℝ ≤ L * fderiv ℝ φ xp (z - xp) := by
      have hd := line_deriv ((hφd xp).hasFDerivAt.const_mul L) (z - xp)
      refine slope_ge (γ := fun t : ℝ => L * φ (xp + t • (z - xp))) (by simpa using hd) ?_
      intro t ht
      have hut := isMinOn_iff.mp hmin (xp + t • (z - xp)) (Set.mem_univ _)
      simp only [objG] at hut
      rw [← hxp] at hut
      have hepi : (1 - t) • (xp, a) + t • (z, b) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
        hgconv (by simp [ha]) (by simp [hb]) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
          (by ring)
      have heq : (1 - t) • xp + t • z = xp + t • (z - xp) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, heq] at hepi
      rw [ha] at hut
      have h2 : ((L * φ (xp + t • (z - xp)) : ℝ) : EReal) + g (xp + t • (z - xp)) -
          ((⟪v, xp + t • (z - xp)⟫_ℝ : ℝ) : EReal) ≤
          (((L * φ (xp + t • (z - xp))) + ((1 - t) * a + t * b) -
            ⟪v, xp + t • (z - xp)⟫_ℝ : ℝ) : EReal) := by
        rw [EReal.coe_sub, EReal.coe_add]
        exact EReal.sub_le_sub (add_le_add_right hepi _) le_rfl
      have h3 := hut.trans h2
      rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
      simp only [zero_smul, add_zero, inner_add_right, inner_smul_right] at h3 ⊢
      nlinarith
    rw [hb, EReal.coe_le_coe_iff]
    rw [← inner_grad] at hA
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hA ⊢
    linarith
  have hv26 : L • gradient φ y - gradient f y + gradient h (x k) - L • gradient φ xp =
      v - L • gradient φ xp := by rw [hv, hξ]
  refine ⟨?_, ?_⟩
  · rw [hv26]
    refine ⟨by rw [ha]; exact EReal.coe_ne_top a, fun z => ?_⟩
    rw [ha, ← EReal.coe_add]
    exact h26 z
  · have hw : L • (gradient φ y - gradient φ xp) + gradient f xp - gradient f y +
        gradient h (x k) - gradient h xp =
        (v - L • gradient φ xp) + gradient f xp - gradient h xp := by
      rw [hv, hξ, smul_sub]; abel
    rw [hw]
    set w := (v - L • gradient φ xp) + gradient f xp - gradient h xp with hwdef
    have hobj : ∀ z (c : ℝ), g z = (c : EReal) →
        objF f g h z = ((f z + c - h z : ℝ) : EReal) := by
      intro z c hc
      simp [objF, hc, EReal.coe_add, EReal.coe_sub]
    have hFxp : objF f g h xp ≠ ⊤ := by rw [hobj xp a ha]; exact EReal.coe_ne_top _
    refine ⟨hFxp, fun _ => xp, fun _ => w, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds, fun _ => ⟨hFxp, fun ε hε => ?_⟩⟩
    have hfo := (hfd xp).hasFDerivAt.isLittleO.def (show 0 < ε / 2 by linarith)
    have hho := (hh xp).hasFDerivAt.isLittleO.def (show 0 < ε / 2 by linarith)
    filter_upwards [hfo, hho] with z hfz hhz
    by_cases hgz : g z = ⊤
    · have : objF f g h z = ⊤ := by simp [objF, hgz]
      rw [this]; exact le_top
    obtain ⟨c, hc⟩ : ∃ c : ℝ, g z = c := ⟨(g z).toReal, (EReal.coe_toReal hgz (hgbot _)).symm⟩
    have h26z := h26 z
    rw [hc, EReal.coe_le_coe_iff] at h26z
    rw [hobj xp a ha, hobj z c hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [Real.norm_eq_abs, abs_le] at hfz hhz
    rw [← inner_grad] at hfz hhz
    simp only [hwdef, inner_add_left, inner_sub_left] at h26z ⊢
    nlinarith [hfz.1, hfz.2, hhz.1, hhz.2]
