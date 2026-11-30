-- Prove2me | solution 1 for KannanLattice.John.john_ellipsoid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:55.816665+00:00
-- url     : https://prove2.me/submissions/405ae906-594c-4140-bea0-59faa07b03b0

import Mathlib

namespace KannanLattice.John

open scoped RealInnerProductSpace

lemma key_arith (m : ℕ) (t : ℝ) (ht : (m:ℝ) + 1 < t) :
    0 < (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) ∧
    0 < 1 - (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) * (t+1) ∧
    (1 - (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) * (t-1))^(m+2) <
      (1 - (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) * (t+1))^m := by
  set lam := (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) with hlamd
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have ht1 : 1 < t := by linarith
  have hD : 0 < ((m+1:ℝ)^2+1)*(t+1)^2 := by positivity
  have hlam : 0 < lam := div_pos (by linarith) hD
  have hlamdef : lam * (((m+1:ℝ)^2+1)*(t+1)^2) = t - (m+1) := div_mul_cancel₀ _ hD.ne'
  have hC : (2:ℝ) ≤ (m+1:ℝ)^2+1 := by nlinarith
  have hx1 : lam * (t+1) < 1 := by
    by_contra h
    push Not at h
    have h2 : lam * (t+1) * (((m+1:ℝ)^2+1)*(t+1)) ≥ 1 * (((m+1:ℝ)^2+1)*(t+1)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have : lam * (t+1) * (((m+1:ℝ)^2+1)*(t+1)) = t - (m+1) := by rw [← hlamdef]; ring
    nlinarith
  have hy0 : 0 ≤ lam * (t-1) := by nlinarith
  have hyx : lam * (t-1) ≤ lam * (t+1) := by nlinarith
  -- key: m(m+2) lam (t^2-1) < 2(t-(m+1))
  have hkey : (m:ℝ)*(m+2) * lam * (t^2-1) < 2*(t-(m+1)) := by
    have e1 : (m:ℝ)*(m+2) * lam * (t^2-1) ≤ (m:ℝ)*(m+2) * lam * (t+1)^2 := by
      have : (0:ℝ) ≤ (m:ℝ)*(m+2) * lam := by positivity
      nlinarith
    have e2 : (m:ℝ)*(m+2) * lam * (t+1)^2 < ((m+1:ℝ)^2+1) * lam * (t+1)^2 := by
      have : (0:ℝ) < lam * (t+1)^2 := by positivity
      nlinarith
    have e3 : ((m+1:ℝ)^2+1) * lam * (t+1)^2 = t - (m+1) := by rw [← hlamdef]; ring
    linarith
  refine ⟨hlam, by linarith, ?_⟩
  set x := lam * (t+1) with hx
  set y := lam * (t-1) with hy
  have hbern1 : 1 - (m:ℝ) * x ≤ (1 - x)^m := by
    have := one_add_mul_le_pow (a := -x) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using this
  have hbern2 : 1 + ((m:ℝ)+2) * y ≤ (1 + y)^(m+2) := by
    have := one_add_mul_le_pow (a := y) (by linarith) (m+2)
    simpa using this
  have hprod : (1 - y)^(m+2) * (1+y)^(m+2) ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  have hb0 : 0 ≤ (1 - y)^(m+2) := pow_nonneg (by linarith) _
  have h3 : (1 - y)^(m+2) * (1 + ((m:ℝ)+2) * y) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hbern2 hb0) hprod
  have h4 : 1 < (1 - (m:ℝ) * x) * (1 + ((m:ℝ)+2) * y) := by
    have : (1 - (m:ℝ) * x) * (1 + ((m:ℝ)+2) * y) - 1
        = lam * (2*(t-(m+1)) - (m:ℝ)*(m+2) * lam * (t^2-1)) := by
      rw [hx, hy]; ring
    have : 0 < lam * (2*(t-(m+1)) - (m:ℝ)*(m+2) * lam * (t^2-1)) :=
      mul_pos hlam (by linarith)
    linarith
  have hpos : 0 < 1 + ((m:ℝ)+2) * y := by positivity
  have h5 : (1 - y)^(m+2) < 1 - (m:ℝ) * x := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h hpos.le
    linarith
  linarith

lemma det_M {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (hE : Module.finrank ℝ E = m + 1) (u : E) (hu : ‖u‖ = 1) (a b : ℝ) :
    (b • ContinuousLinearMap.id ℝ E + (a - b) • (innerSL ℝ u).smulRight u).det
      = a * b ^ m := by
  have horth : Orthonormal ℝ (({0} : Set (Fin (m+1))).domRestrict (fun _ => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim _ _
    subst this
    rw [if_pos rfl]
    show ⟪u, u⟫ = 1
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (m+1)) (𝕜 := ℝ) (by simp [hE]) horth
  have he0 : e 0 = u := he 0 rfl
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e.toBasis]
  have hmat : LinearMap.toMatrix e.toBasis e.toBasis
      ((b • ContinuousLinearMap.id ℝ E + (a - b) • (innerSL ℝ u).smulRight u :
        E →L[ℝ] E) : E →ₗ[ℝ] E) = Matrix.diagonal (fun i => if i = 0 then a else b) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hij := orthonormal_iff_ite.mp e.orthonormal
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_right, inner_smul_right, Matrix.diagonal_apply]
    rw [← he0, hij, hij, hij]
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : i = 0
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · by_cases h2 : i = 0
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

/-- If `‖q - s • y‖ ≤ 1 - s` with `s ∈ [0,1]`, then `A q + c ∈ K`. -/
lemma mem_of_close {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hconv : Convex ℝ K) (A : E →L[ℝ] E) (c : E)
    (hA : ∀ y : E, ‖y‖ ≤ 1 → A y + c ∈ K) (y : E) (hy : A y + c ∈ K) (q : E) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq : ‖q - s • y‖ ≤ 1 - s) : A q + c ∈ K := by
  rcases eq_or_lt_of_le hs1 with h | h
  · subst h
    have : q - (1:ℝ) • y = 0 := norm_le_zero_iff.mp (by simpa using hq)
    have : q = y := by rw [one_smul] at this; exact sub_eq_zero.mp this
    rw [this]; exact hy
  · have h1s : 0 < 1 - s := by linarith
    set w := (1 - s)⁻¹ • (q - s • y) with hw
    have hwn : ‖w‖ ≤ 1 := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1s]
      rw [inv_mul_le_iff₀ h1s]; linarith
    have hq' : q = s • y + (1 - s) • w := by
      rw [hw, smul_smul, mul_inv_cancel₀ h1s.ne', one_smul]; abel
    have := hconv hy (hA w hwn) hs0 h1s.le (by ring)
    convert this using 1
    rw [hq', map_add, map_smul, map_smul]
    module

/-- The real-arithmetic core of the containment. -/
lemma core_ineq (t lam a b w1 N : ℝ) (hN : N ≤ 1) (hb : 0 ≤ b ^ 2)
    (hab : a * (1 - lam * (t - 1)) = 1) (hb2 : b ^ 2 = (1 - lam * (t + 1)) * a) :
    b^2 * N + 2 * b * ((a - b) * w1 + a - 1 - lam * a * (w1 + 1) * t) * w1
      + ((a - b) * w1 + a - 1 - lam * a * (w1 + 1) * t) ^ 2
      ≤ (1 - lam * a * (w1 + 1)) ^ 2 := by
  have hid : (1 - lam * a * (w1 + 1)) ^ 2 = b^2 * N + 2 * b * ((a - b) * w1 + a - 1 - lam * a * (w1 + 1) * t) * w1
      + ((a - b) * w1 + a - 1 - lam * a * (w1 + 1) * t) ^ 2 + b^2 * (1 - N) := by
    linear_combination (-(a * (1 - lam * (t + 1)) * (w1 + 1)^2)) * hab + (-(1 - w1^2)) * hb2
  have : 0 ≤ b^2 * (1 - N) := mul_nonneg hb (by linarith)
  linarith

lemma contain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 1) (t lam a b : ℝ) (hlam : 0 ≤ lam)
    (hα : 0 ≤ 1 - lam * (t + 1)) (ha : 0 < a)
    (hab : a * (1 - lam * (t - 1)) = 1) (hb2 : b ^ 2 = (1 - lam * (t + 1)) * a) :
    0 ≤ lam * a * (⟪u, w⟫ + 1) ∧ lam * a * (⟪u, w⟫ + 1) ≤ 1 ∧
      ‖(b • w + ((a - b) * ⟪u, w⟫) • u + (a - 1) • u) - (lam * a * (⟪u, w⟫ + 1)) • (t • u)‖
        ≤ 1 - lam * a * (⟪u, w⟫ + 1) := by
  set w1 := ⟪u, w⟫ with hw1
  have hcs : |w1| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm u w
    rw [hu, one_mul] at this; exact this
  have hw1a : |w1| ≤ 1 := hcs.trans hw
  have hw1b : -1 ≤ w1 ∧ w1 ≤ 1 := abs_le.mp hw1a
  have hs0 : 0 ≤ lam * a * (w1 + 1) := by
    exact mul_nonneg (mul_nonneg hlam ha.le) (by linarith [hw1b.1])
  have hs1 : lam * a * (w1 + 1) ≤ 1 := by
    have h2 : lam * a * (w1 + 1) ≤ lam * a * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : lam * a * 2 ≤ 1 := by
      -- 2 lam ≤ β = 1 - lam (t-1), times a
      have : 2 * lam ≤ 1 - lam * (t - 1) := by linarith
      have := mul_le_mul_of_nonneg_left this ha.le
      nlinarith
    linarith
  refine ⟨hs0, hs1, ?_⟩
  set s := lam * a * (w1 + 1) with hs
  set k := (a - b) * w1 + a - 1 - s * t with hk
  have hv : (b • w + ((a - b) * w1) • u + (a - 1) • u) - s • (t • u) = b • w + k • u := by
    rw [hk]; module
  rw [hv]
  have hn : ‖b • w + k • u‖ ^ 2 = b^2 * ‖w‖^2 + 2 * b * k * w1 + k ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ← hw1, hu, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring
  have hN : ‖w‖^2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hc := core_ineq t lam a b w1 (‖w‖^2) hN (sq_nonneg b) hab hb2
  have hsq : ‖b • w + k • u‖ ^ 2 ≤ (1 - s) ^ 2 := by
    rw [hn, hk, hs]; linarith
  have h1s : 0 ≤ 1 - s := by linarith
  nlinarith [norm_nonneg (b • w + k • u)]

lemma exists_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hcpt : IsCompact K)
    (hint : (interior K).Nonempty) :
    ∃ A0 : E →L[ℝ] E, ∃ c0 : E, (∀ y : E, ‖y‖ ≤ 1 → A0 y + c0 ∈ K) ∧ A0.det ≠ 0 ∧
      ∀ A : E →L[ℝ] E, ∀ c : E, (∀ y : E, ‖y‖ ≤ 1 → A y + c ∈ K) → |A.det| ≤ |A0.det| := by
  set P : Set ((E →L[ℝ] E) × E) := {p | ∀ y : E, ‖y‖ ≤ 1 → p.1 y + p.2 ∈ K} with hP
  have hPeq : P = ⋂ y ∈ Metric.closedBall (0:E) 1,
      (fun p : (E →L[ℝ] E) × E => p.1 y + p.2) ⁻¹' K := by
    ext p; simp [hP]
  have hclosed : IsClosed P := by
    rw [hPeq]
    refine isClosed_biInter fun y _ => hcpt.isClosed.preimage ?_
    exact (continuous_fst.clm_apply continuous_const).add continuous_snd
  set D := Metric.diam K
  have hsub : P ⊆ Metric.closedBall (0 : E →L[ℝ] E) D ×ˢ K := by
    intro p hp
    have hc : p.2 ∈ K := by simpa using hp 0 (by simp)
    refine ⟨?_, hc⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm Metric.diam_nonneg fun x hx => ?_
    have h1 := hp x hx.le
    have := Metric.dist_le_diam_of_mem hcpt.isBounded h1 hc
    simpa [dist_eq_norm] using this
  have hcP : IsCompact P :=
    ((isCompact_closedBall _ _).prod hcpt).of_isClosed_subset hclosed hsub
  obtain ⟨x0, hx0⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  have hfeas0 : ((ε/2) • ContinuousLinearMap.id ℝ E, x0) ∈ P := by
    intro y hy
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    nlinarith [norm_nonneg y]
  have hdet0 : ((ε/2) • ContinuousLinearMap.id ℝ E).det ≠ 0 := by
    rw [ContinuousLinearMap.det]
    simp only [ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    exact pow_ne_zero _ (half_pos hε).ne'
  have hcont : Continuous fun p : (E →L[ℝ] E) × E => |p.1.det| :=
    continuous_abs.comp (ContinuousLinearMap.continuous_det.comp continuous_fst)
  obtain ⟨p0, hp0, hmax⟩ := hcP.exists_isMaxOn ⟨_, hfeas0⟩ hcont.continuousOn
  refine ⟨p0.1, p0.2, hp0, ?_, fun A c hAc => hmax (a := (A, c)) hAc⟩
  intro h
  have := hmax (a := _) hfeas0
  simp only [Set.mem_setOf_eq, h, abs_zero] at this
  exact hdet0 (abs_nonpos_iff.mp this)


theorem john_ellipsoid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hconv : Convex ℝ K) (hcpt : IsCompact K)
    (hint : (interior K).Nonempty) :
    ∃ (A : E ≃L[ℝ] E) (c : E), (∀ y : E, ‖y‖ ≤ 1 → A y + c ∈ K) ∧
      ∀ x ∈ K, ‖A.symm (x - c)‖ ≤ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨A0, c0, hfeas, hdet, hmax⟩ := exists_max K hcpt hint
  have hunit : IsUnit (A0 : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hbij : Function.Bijective (A0 : E →ₗ[ℝ] E) := (Module.End.isUnit_iff _).mp hunit
  let A : E ≃L[ℝ] E := (LinearEquiv.ofBijective (A0 : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  have hA : ∀ y, A y = A0 y := fun y => rfl
  refine ⟨A, c0, fun y hy => by rw [hA]; exact hfeas y hy, ?_⟩
  intro x hx
  by_contra hcon
  push Not at hcon
  set y := A.symm (x - c0) with hy
  set t := ‖y‖ with ht
  have hAy : A0 y + c0 = x := by
    rw [← hA, hy, ContinuousLinearEquiv.apply_symm_apply]; abel
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) hcon
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at ht; linarith
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [hm] at hcon; push_cast at hcon
  obtain ⟨hlam, hα, hkey⟩ := key_arith m t hcon
  set lam := (t - (m+1)) / (((m+1:ℝ)^2+1)*(t+1)^2) with hlamd
  set α := 1 - lam * (t+1) with hαd
  set β := 1 - lam * (t-1) with hβd
  have hβ : 0 < β := by
    have : lam * (t - 1) ≤ lam * (t + 1) := by nlinarith
    linarith
  set a := β⁻¹ with had
  have ha : 0 < a := inv_pos.mpr hβ
  have hab : a * β = 1 := inv_mul_cancel₀ hβ.ne'
  set b := Real.sqrt (α * a) with hbd
  have hb2 : b ^ 2 = α * a := Real.sq_sqrt (by positivity)
  set u := t⁻¹ • y with hud
  have hu : ‖u‖ = 1 := by
    rw [hud, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0, ← ht, inv_mul_cancel₀ ht0.ne']
  have hyu : y = t • u := by rw [hud, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  set M : E →L[ℝ] E := b • ContinuousLinearMap.id ℝ E + (a - b) • (innerSL ℝ u).smulRight u
    with hMd
  have hMw : ∀ w, M w = b • w + ((a - b) * ⟪u, w⟫) • u := by
    intro w
    simp only [hMd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_smul]
  have hfeas' : ∀ w : E, ‖w‖ ≤ 1 → (A0.comp M) w + (A0 ((a - 1) • u) + c0) ∈ K := by
    intro w hw
    obtain ⟨hs0, hs1, hcl⟩ := contain u w hu hw t lam a b hlam.le hα.le ha
      (by rw [mul_comm] at hab ⊢; exact hab) (by rw [hb2])
    have heq : (A0.comp M) w + (A0 ((a - 1) • u) + c0)
        = A0 (b • w + ((a - b) * ⟪u, w⟫) • u + (a - 1) • u) + c0 := by
      rw [ContinuousLinearMap.comp_apply, hMw, map_add A0 (b • w + _) _]; abel
    rw [heq]
    refine mem_of_close K hconv A0 c0 hfeas (t • u) ?_ _ _ hs0 hs1 hcl
    rw [← hyu, hAy]; exact hx
  have hle := hmax _ _ hfeas'
  have hdetc : (A0.comp M).det = A0.det * (a * b ^ m) := by
    rw [← det_M m hm u hu a b]
    show LinearMap.det ((A0 : E →ₗ[ℝ] E) ∘ₗ (M : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp]
  rw [hdetc, abs_mul] at hle
  have hpow : a ^ (m+2) * β ^ (m+2) = 1 := by rw [← mul_pow, hab, one_pow]
  have hsq : 1 < (a * b ^ m) ^ 2 := by
    have e1 : (a * b ^ m) ^ 2 = α ^ m * a ^ (m+2) := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hb2, mul_pow]; ring
    rw [e1]
    have hap : 0 < a ^ (m+2) := pow_pos ha _
    nlinarith
  have hpos : 0 ≤ a * b ^ m := by positivity
  have hgt : 1 < a * b ^ m := by nlinarith
  have hd0 : 0 < |A0.det| := abs_pos.mpr hdet
  rw [abs_of_pos (by linarith : (0:ℝ) < a * b ^ m)] at hle
  nlinarith

end KannanLattice.John

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hconv : Convex ℝ K) (hcpt : IsCompact K)
    (hint : (interior K).Nonempty) :
    ∃ (A : E ≃L[ℝ] E) (c : E), (∀ y : E, ‖y‖ ≤ 1 → A y + c ∈ K) ∧
      ∀ x ∈ K, ‖A.symm (x - c)‖ ≤ (Module.finrank ℝ E : ℝ) :=
  KannanLattice.John.john_ellipsoid K hconv hcpt hint
