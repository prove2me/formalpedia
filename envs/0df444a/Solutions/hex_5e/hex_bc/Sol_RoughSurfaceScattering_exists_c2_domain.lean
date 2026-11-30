-- Prove2me | solution 1 for RoughSurfaceScattering.exists_c2_domain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T15:39:59.785801+00:00
-- url     : https://prove2.me/submissions/c74f0a5c-f673-4b12-b79d-67ac28b5297c

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open Filter Topology Set
open RoughSurfaceScattering



/-- bounded and uniformly Hölder with exponent `α` -/
def HolB (α : ℝ) (g : ℝ → ℝ) : Prop :=
  (∃ B, ∀ t, |g t| ≤ B) ∧ ∃ C, ∀ s t, |g s - g t| ≤ C * |s - t| ^ α

lemma HolB.add {α : ℝ} {a b : ℝ → ℝ} (ha : HolB α a) (hb : HolB α b) : HolB α (fun t => a t + b t) := by
  obtain ⟨⟨A, hA⟩, ⟨C1, hC1⟩⟩ := ha
  obtain ⟨⟨B, hB⟩, ⟨C2, hC2⟩⟩ := hb
  refine ⟨⟨A + B, fun t => (abs_add_le _ _).trans (add_le_add (hA t) (hB t))⟩, ⟨C1 + C2, fun s t => ?_⟩⟩
  calc |a s + b s - (a t + b t)| = |(a s - a t) + (b s - b t)| := by ring_nf
    _ ≤ |a s - a t| + |b s - b t| := abs_add_le _ _
    _ ≤ C1 * |s - t| ^ α + C2 * |s - t| ^ α := add_le_add (hC1 s t) (hC2 s t)
    _ = (C1 + C2) * |s - t| ^ α := by ring

lemma HolB.mul {α : ℝ} {a b : ℝ → ℝ} (ha : HolB α a) (hb : HolB α b) : HolB α (fun t => a t * b t) := by
  obtain ⟨⟨A, hA⟩, ⟨C1, hC1⟩⟩ := ha
  obtain ⟨⟨B, hB⟩, ⟨C2, hC2⟩⟩ := hb
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨⟨A * B, fun t => by rw [abs_mul]; exact mul_le_mul (hA t) (hB t) (abs_nonneg _) hA0⟩,
    ⟨A * C2 + B * C1, fun s t => ?_⟩⟩
  have e : a s * b s - a t * b t = a s * (b s - b t) + b t * (a s - a t) := by ring
  rw [e]
  have hp : 0 ≤ |s - t| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  calc |a s * (b s - b t) + b t * (a s - a t)| ≤ |a s| * |b s - b t| + |b t| * |a s - a t| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ A * (C2 * |s - t| ^ α) + B * (C1 * |s - t| ^ α) := by
        gcongr
        · exact hA s
        · exact hC2 s t
        · exact hB t
        · exact hC1 s t
    _ = (A * C2 + B * C1) * |s - t| ^ α := by ring

lemma HolB.const (α c : ℝ) : HolB α (fun _ => c) :=
  ⟨⟨|c|, fun _ => le_rfl⟩, ⟨0, fun s t => by simp⟩⟩

lemma HolB.of_one {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {a : ℝ → ℝ} (ha : HolB 1 a) : HolB α a := by
  obtain ⟨⟨A, hA⟩, ⟨C, hC⟩⟩ := ha
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine ⟨⟨A, hA⟩, ⟨|C| + 2 * A, fun s t => ?_⟩⟩
  have hp : 0 ≤ |s - t| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total |s - t| 1 with h1 | h1
  · have : |s - t| ≤ |s - t| ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (s - t)) h1 hα.le hα1
      simpa using this
    calc |a s - a t| ≤ C * |s - t| ^ (1 : ℝ) := hC s t
      _ ≤ |C| * |s - t| := by rw [Real.rpow_one]; gcongr; exact le_abs_self C
      _ ≤ |C| * |s - t| ^ α := by gcongr
      _ ≤ (|C| + 2 * A) * |s - t| ^ α := by gcongr; linarith
  · have : 1 ≤ |s - t| ^ α := Real.one_le_rpow h1 hα.le
    calc |a s - a t| ≤ |a s| + |a t| := abs_sub _ _
      _ ≤ 2 * A := by linarith [hA s, hA t]
      _ ≤ 2 * A * |s - t| ^ α := le_mul_of_one_le_right (by linarith) this
      _ ≤ (|C| + 2 * A) * |s - t| ^ α := by gcongr; linarith [abs_nonneg C]

lemma HolB.comp_add {α : ℝ} {a : ℝ → ℝ} (ha : HolB α a) (p : ℝ) : HolB α (fun t => a (p + t)) := by
  obtain ⟨⟨A, hA⟩, ⟨C, hC⟩⟩ := ha
  exact ⟨⟨A, fun t => hA _⟩, ⟨C, fun s t => by
    have := hC (p + s) (p + t); rwa [show p + s - (p + t) = s - t by ring] at this⟩⟩

/-- a differentiable function with bounded derivative is Lipschitz -/
lemma holB_one_of_deriv {a : ℝ → ℝ} (hd : Differentiable ℝ a) (hb : ∃ B, ∀ t, |a t| ≤ B)
    (hd' : ∃ D, ∀ t, |deriv a t| ≤ D) : HolB 1 a := by
  obtain ⟨D, hD⟩ := hd'
  refine ⟨hb, ⟨D, fun s t => ?_⟩⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := a) (fun x _ => hd x)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hD x) (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs, Real.rpow_one] using this

/-- the class used for local boundary graphs -/
def C2B (α : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ HolB 1 g ∧ HolB 1 (deriv g) ∧ HolB α (deriv (deriv g))

lemma c2_deriv {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) : Differentiable ℝ a ∧ ContDiff ℝ 1 (deriv a) := by
  have := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) a from ha)
  exact ⟨this.1, this.2.2⟩

lemma deriv_mul_fun {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    deriv (fun t => a t * b t) = fun t => deriv a t * b t + a t * deriv b t := by
  funext t; exact deriv_mul (ha t) (hb t)

lemma deriv_add_fun {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    deriv (fun t => a t + b t) = fun t => deriv a t + deriv b t := by
  funext t; exact deriv_add (ha t) (hb t)

section
variable {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
include hα hα1

lemma C2B.add {a b : ℝ → ℝ} (ha : C2B α a) (hb : C2B α b) : C2B α (fun t => a t + b t) := by
  obtain ⟨ca, a0, a1, a2⟩ := ha
  obtain ⟨cb, b0, b1, b2⟩ := hb
  obtain ⟨da, ca'⟩ := c2_deriv ca
  obtain ⟨db, cb'⟩ := c2_deriv cb
  have d1 := deriv_add_fun da db
  have d2 : deriv (deriv (fun t => a t + b t)) = fun t => deriv (deriv a) t + deriv (deriv b) t := by
    rw [d1]; exact deriv_add_fun (ca'.differentiable one_ne_zero) (cb'.differentiable one_ne_zero)
  refine ⟨ca.add cb, a0.add b0, ?_, ?_⟩
  · rw [d1]; exact a1.add b1
  · rw [d2]; exact a2.add b2

lemma C2B.mul {a b : ℝ → ℝ} (ha : C2B α a) (hb : C2B α b) : C2B α (fun t => a t * b t) := by
  obtain ⟨ca, a0, a1, a2⟩ := ha
  obtain ⟨cb, b0, b1, b2⟩ := hb
  obtain ⟨da, ca'⟩ := c2_deriv ca
  obtain ⟨db, cb'⟩ := c2_deriv cb
  have da' := ca'.differentiable one_ne_zero
  have db' := cb'.differentiable one_ne_zero
  have d1 := deriv_mul_fun da db
  have d2 : deriv (deriv (fun t => a t * b t)) = fun t =>
      (deriv (deriv a) t * b t + deriv a t * deriv b t) +
        (deriv a t * deriv b t + a t * deriv (deriv b) t) := by
    rw [d1, deriv_add_fun (a := fun t => deriv a t * b t) (b := fun t => a t * deriv b t)
      (fun t => (da' t).mul (db t)) (fun t => (da t).mul (db' t)),
      deriv_mul_fun da' db, deriv_mul_fun da db']
  refine ⟨ca.mul cb, a0.mul b0, ?_, ?_⟩
  · rw [d1]; exact (a1.mul b0).add (a0.mul b1)
  · rw [d2]
    exact ((a2.mul (b0.of_one hα hα1)).add ((a1.of_one hα hα1).mul (b1.of_one hα hα1))).add
      (((a1.of_one hα hα1).mul (b1.of_one hα hα1)).add ((a0.of_one hα hα1).mul b2))
end

lemma C2B.const (α c : ℝ) : C2B α (fun _ => c) := by
  refine ⟨contDiff_const, HolB.const 1 c, ?_, ?_⟩
  · simp only [deriv_const']; exact HolB.const 1 0
  · simp only [deriv_const']; exact HolB.const α 0

lemma C2B.shift {α : ℝ} {a : ℝ → ℝ} (ha : C2B α a) (p q : ℝ) : C2B α (fun t => a (p + t) - q) := by
  obtain ⟨ca, a0, a1, a2⟩ := ha
  have d1 : deriv (fun t => a (p + t) - q) = fun t => deriv a (p + t) := by
    funext t; rw [deriv_sub_const, deriv_comp_const_add]
  have d2 : deriv (deriv (fun t => a (p + t) - q)) = fun t => deriv (deriv a) (p + t) := by
    rw [d1]; funext t; exact deriv_comp_const_add _ _ _
  refine ⟨(ca.comp (contDiff_const.add contDiff_id)).sub contDiff_const, ?_, ?_, ?_⟩
  · exact (a0.comp_add p).add (HolB.const 1 (-q)) |> fun h => by
      simpa [sub_eq_add_neg] using h
  · rw [d1]; exact a1.comp_add p
  · rw [d2]; exact a2.comp_add p

lemma C2B.isC2Lambda {α : ℝ} {a : ℝ → ℝ} (ha : C2B α a) : IsC2Lambda α a := by
  refine ⟨ha.1, ?_⟩
  obtain ⟨C, hC⟩ := ha.2.2.2.2
  refine ⟨C, fun s t => ?_⟩
  have e : iteratedDeriv 2 a = deriv (deriv a) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [e]; exact hC s t

lemma C2B.of_f {lam : ℝ} {f : ℝ → ℝ} (hf : IsBC1Alpha 1 f) (hf' : IsC2Lambda lam f) : C2B lam f := by
  obtain ⟨hd, -, hb, ⟨D, hD⟩, ⟨L, hL⟩⟩ := hf
  have hL0 : ∀ s t, |deriv f s - deriv f t| ≤ L * |s - t| := fun s t => by
    have := hL s t; rwa [Real.rpow_one] at this
  have hc1 := c2_deriv hf'.1
  refine ⟨hf'.1, holB_one_of_deriv hd hb ⟨D, hD⟩, ⟨⟨D, hD⟩, ⟨L, hL⟩⟩, ?_, ?_⟩
  · refine ⟨|L|, fun t => ?_⟩
    have hlip : LipschitzWith (Real.toNNReal |L|) (deriv f) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg L)]
      exact (hL0 s t).trans (by gcongr; exact le_abs_self L)
    have := norm_deriv_le_of_lipschitz (x₀ := t) hlip
    rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (abs_nonneg L)] at this
  · obtain ⟨C, hC⟩ := hf'.2
    refine ⟨C, fun s t => ?_⟩
    have e : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have := hC s t; rwa [e] at this

lemma deriv_zero_of_const_on {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) {c : ℝ}
    (hg : ∀ t ∈ V, g t = c) : ∀ t ∈ V, deriv g t = 0 := by
  intro t ht
  have : g =ᶠ[𝓝 t] fun _ => c := by
    filter_upwards [hV.mem_nhds ht] with u hu using hg u hu
  rw [this.deriv_eq]; simp

lemma bdd_of_compact_support {g : ℝ → ℝ} (hc : Continuous g) (R : ℝ)
    (hz : ∀ t, R < |t| → g t = 0) : ∃ B, ∀ t, |g t| ≤ B := by
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun t ht => hz t ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht; exact ht
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨B, fun t => by rw [← Real.norm_eq_abs]; exact hB t⟩

lemma C2B.of_smooth {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (R c : ℝ)
    (hR : ∀ t, R < |t| → g t = c) : C2B α g := by
  have hV : IsOpen {t : ℝ | R < |t|} := isOpen_lt continuous_const continuous_abs
  have z1 := deriv_zero_of_const_on hV hR
  have z2 := deriv_zero_of_const_on hV z1
  have z3 := deriv_zero_of_const_on hV z2
  have h3 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) g from hg)
  have h2 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (deriv g) from h3.2.2)
  have h1 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv (deriv g)) from h2.2.2)
  have b0 : ∃ B, ∀ t, |g t| ≤ B := by
    obtain ⟨B, hB⟩ := bdd_of_compact_support (g := fun t => g t - c) (hg.continuous.sub continuous_const) R
      (fun t ht => by rw [hR t ht, sub_self])
    exact ⟨B + |c|, fun t => by
      have := hB t
      calc |g t| = |(g t - c) + c| := by ring_nf
        _ ≤ |g t - c| + |c| := abs_add_le _ _
        _ ≤ B + |c| := by linarith⟩
  have b1 := bdd_of_compact_support h3.2.2.continuous R z1
  have b2 := bdd_of_compact_support h2.2.2.continuous R z2
  have b3 := bdd_of_compact_support h1.2.2.continuous R z3
  refine ⟨hg.of_le (by norm_num), holB_one_of_deriv h3.1 b0 b1, holB_one_of_deriv h2.1 b1 b2,
    (holB_one_of_deriv h1.1 b2 b3).of_one hα hα1⟩


lemma norm_sq_R2 (y : R2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

noncomputable def rotQ (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : R2 ≃ₗᵢ[ℝ] R2 where
  toFun y := pt (b * y 0 - a * y 1) (a * y 0 + b * y 1)
  invFun y := pt (b * y 0 + a * y 1) (-a * y 0 + b * y 1)
  map_add' y z := by ext i; fin_cases i <;> simp [pt] <;> ring
  map_smul' c y := by ext i; fin_cases i <;> simp [pt] <;> ring
  left_inv y := by
    ext i; fin_cases i <;> simp [pt]
    · linear_combination y 0 * hab
    · linear_combination y 1 * hab
  right_inv y := by
    ext i; fin_cases i <;> simp [pt]
    · linear_combination y 0 * hab
    · linear_combination y 1 * hab
  norm_map' y := by
    have h1 := norm_sq_R2 y
    have h2 := norm_sq_R2 (pt (b * y 0 - a * y 1) (a * y 0 + b * y 1))
    simp only [pt] at h2
    simp at h2
    have : ‖(pt (b * y 0 - a * y 1) (a * y 0 + b * y 1) : R2)‖ ^ 2 = ‖y‖ ^ 2 := by
      simp only [pt]; rw [h2, h1]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hab
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

lemma rotQ_apply (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (y : R2) :
    rotQ a b hab y = pt (b * y 0 - a * y 1) (a * y 0 + b * y 1) := rfl

lemma abs_coord_le'' (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  have h := norm_sq_R2 y
  have h0 : 0 ≤ ‖y‖ := norm_nonneg _
  fin_cases i <;> simp <;> apply abs_le_of_sq_le_sq' _ h0 |>.elim (fun a b => abs_le.mpr ⟨a, b⟩) <;>
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

lemma contDiff_bump_mul_sqrt (c0 ρ : ℝ) (χ : ContDiffBump c0) (hχ : χ.rOut < ρ) :
    ContDiff ℝ 3 (fun t => χ t * Real.sqrt (ρ ^ 2 - (t - c0) ^ 2)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t - c0| < ρ
  · have hpos : ρ ^ 2 - (t - c0) ^ 2 ≠ 0 := by
      have : (t - c0) ^ 2 < ρ ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ ht (abs_nonneg _) two_ne_zero
      linarith
    exact χ.contDiff.contDiffAt.mul
      ((contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).pow 2)).sqrt hpos)
  · push_neg at ht
    have hev : (fun t => χ t * Real.sqrt (ρ ^ 2 - (t - c0) ^ 2)) =ᶠ[𝓝 t] fun _ => 0 := by
      have hV : IsOpen {u : ℝ | χ.rOut < |u - c0|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      filter_upwards [hV.mem_nhds (show χ.rOut < |t - c0| by linarith)] with u hu
      rw [χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hu.le), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

noncomputable def bumpD (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℝ) :=
  ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩

noncomputable def gd (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : ℝ :=
  bumpD ρ hρ t * Real.sqrt (ρ ^ 2 - (t - 0) ^ 2) - bumpD ρ hρ t * ρ

lemma gd_C2B (ρ : ℝ) (hρ : 0 < ρ) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) : C2B lam (gd ρ hρ) := by
  have hs := contDiff_bump_mul_sqrt 0 ρ (bumpD ρ hρ) (by simp [bumpD]; linarith)
  have hc : ContDiff ℝ 3 (gd ρ hρ) :=
    hs.sub ((bumpD ρ hρ).contDiff.mul contDiff_const)
  refine C2B.of_smooth h0 h1 hc (3 * ρ / 4) 0 fun t ht => ?_
  have : bumpD ρ hρ t = 0 := (bumpD ρ hρ).zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; simp [bumpD]; linarith)
  simp [gd, this]

lemma gd_eq (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : |t| ≤ ρ / 2) :
    gd ρ hρ t = Real.sqrt (ρ ^ 2 - t ^ 2) - ρ := by
  have : bumpD ρ hρ t = 1 := (bumpD ρ hρ).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; simpa [bumpD] using ht)
  simp [gd, this]

lemma disc_rep (c p : R2) (ρ : ℝ) (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (lam : ℝ) (h0 : 0 < lam)
    (h1 : lam ≤ 1) :
    ∃ (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ) (g : ℝ → ℝ), 0 < r ∧ IsC2Lambda lam g ∧
      ∀ x ∈ Metric.ball p r, (x ∈ Metric.ball c ρ ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)) := by
  set a := (p - c) 0 / ρ
  set b := (p - c) 1 / ρ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have := norm_sq_R2 (p - c)
    rw [hp] at this
    simp only [a, b, div_pow]
    field_simp
    linarith
  refine ⟨rotQ a b hab, ρ / 4, gd ρ hρ, by positivity, (gd_C2B ρ hρ lam h0 h1).isC2Lambda, ?_⟩
  intro x hx
  set u := rotQ a b hab (x - p)
  have hu : ‖u‖ < ρ / 4 := by
    rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]; exact hx
  have hu0 := (abs_coord_le'' u 0).trans_lt hu
  have hu1 := (abs_coord_le'' u 1).trans_lt hu
  have hQpc : rotQ a b hab (p - c) = pt 0 ρ := by
    rw [rotQ_apply]
    have ha : (p - c) 0 = a * ρ := by simp only [a]; field_simp
    have hb : (p - c) 1 = b * ρ := by simp only [b]; field_simp
    rw [ha, hb]
    congr 1
    · ring
    · linear_combination ρ * hab
  have hxc : ‖x - c‖ ^ 2 = u 0 ^ 2 + (u 1 + ρ) ^ 2 := by
    have e : x - c = (x - p) + (p - c) := by abel
    rw [← LinearIsometryEquiv.norm_map (rotQ a b hab), e, map_add, hQpc, norm_sq_R2]
    simp [u, pt]
  rw [Metric.mem_ball, dist_eq_norm, gd_eq ρ hρ _ (by linarith [abs_nonneg (u 0)])]
  have hpos : 0 ≤ u 1 + ρ := by linarith [neg_abs_le (u 1)]
  rw [show (u 1 < Real.sqrt (ρ ^ 2 - u 0 ^ 2) - ρ) ↔ (u 1 + ρ < Real.sqrt (ρ ^ 2 - u 0 ^ 2)) by
    constructor <;> intro h <;> linarith, Real.lt_sqrt hpos]
  constructor
  · intro h
    have : ‖x - c‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith
  · intro h
    have : ‖x - c‖ ^ 2 < ρ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hρ.le this


lemma pt_lin' (a b : ℝ) : pt a b = a • pt 1 0 + b • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma continuous_pt2 : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) := by
  have : (fun q : ℝ × ℝ => pt q.1 q.2) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; exact pt_lin' q.1 q.2
  rw [this]; fun_prop

lemma cont_c0 : Continuous (fun x : R2 => x 0) := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
lemma cont_c1 : Continuous (fun x : R2 => x 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous

lemma ball_iff_sq (s0 m ρ : ℝ) (hρ : 0 < ρ) (x : R2) :
    x ∈ Metric.ball (pt s0 m) ρ ↔
      |x 0 - s0| < ρ ∧ m - Real.sqrt (ρ ^ 2 - (x 0 - s0) ^ 2) < x 1 ∧
        x 1 < m + Real.sqrt (ρ ^ 2 - (x 0 - s0) ^ 2) := by
  have hn : ‖x - pt s0 m‖ ^ 2 = (x 0 - s0) ^ 2 + (x 1 - m) ^ 2 := by
    rw [norm_sq_R2]; simp [pt]
  rw [Metric.mem_ball, dist_eq_norm]
  have key : (‖x - pt s0 m‖ < ρ) ↔ (x 0 - s0) ^ 2 + (x 1 - m) ^ 2 < ρ ^ 2 := by
    rw [← hn]
    constructor
    · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    · intro h; exact lt_of_pow_lt_pow_left₀ 2 hρ.le h
  rw [key]
  constructor
  · intro h
    have h1 : |x 0 - s0| < ρ := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x 1 - m)]) hρ.le
    have h2 : |x 1 - m| < Real.sqrt (ρ ^ 2 - (x 0 - s0) ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
    rw [abs_lt] at h2
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : |x 1 - m| < Real.sqrt (ρ ^ 2 - (x 0 - s0) ^ 2) := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at h4
    linarith

lemma norm_le_coords (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := norm_sq_R2 x
  have : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [h]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
    (hf' : IsC2Lambda lam f) (s0 δ : ℝ) (hδ : 0 < δ) :
    ∃ D0 : Set R2, IsC2LambdaDomain lam D0 ∧
      Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 ∧ D0 ⊆ Dminus f := by
  obtain ⟨C0, hC0⟩ := hf.2.2.1
  have hC00 : 0 ≤ C0 := (abs_nonneg _).trans (hC0 0)
  have fc : Continuous f := hf.1.continuous
  set ρ : ℝ := 2 * δ + 2 with hρ
  set m : ℝ := -C0 - 1 - ρ with hm
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  let θ : ContDiffBump s0 := ⟨2 * δ, 2 * δ + 1, by linarith, by linarith⟩
  let χ : ContDiffBump s0 := ⟨2 * δ + 3 / 2, 2 * δ + 7 / 4, by linarith, by linarith⟩
  set sq : ℝ → ℝ := fun t => Real.sqrt (ρ ^ 2 - (t - s0) ^ 2) with hsq
  set T : ℝ → ℝ := fun t => θ t * f t + (1 - θ t) * (m + sq t) with hT
  set Tg : ℝ → ℝ := fun t => θ t * f t + (1 - θ t) * (m + χ t * sq t) with hTg
  set c : R2 := pt s0 m with hc
  set D0 : Set R2 := {x : R2 | |x 0 - s0| < ρ ∧ m - sq (x 0) < x 1 ∧ x 1 < T (x 0)} with hD0
  -- basic facts
  have sq0 : ∀ t, 0 ≤ sq t := fun t => Real.sqrt_nonneg _
  have sqρ : ∀ t, sq t ≤ ρ := fun t => by
    simp only [hsq]
    calc Real.sqrt (ρ ^ 2 - (t - s0) ^ 2) ≤ Real.sqrt (ρ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t - s0)])
      _ = ρ := Real.sqrt_sq hρ0.le
  have sqpos : ∀ t, |t - s0| < ρ → 0 < sq t := fun t ht => by
    simp only [hsq]
    apply Real.sqrt_pos.mpr
    have : (t - s0) ^ 2 < ρ ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ ht (abs_nonneg _) two_ne_zero
    linarith
  have θ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1 := fun t => ⟨θ.nonneg, θ.le_one⟩
  have topf : ∀ t, m + sq t < f t := fun t => by
    have := sqρ t; have := neg_abs_le (f t); have := hC0 t; rw [hm]; linarith
  have Ttop : ∀ t, m + sq t ≤ T t := fun t => by
    simp only [hT]; nlinarith [θ01 t, topf t]
  have Tf : ∀ t, T t ≤ f t := fun t => by
    simp only [hT]; nlinarith [θ01 t, topf t]
  have sqc : Continuous sq :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
  have Tc : Continuous T := by
    simp only [hT]
    exact (θ.continuous.mul fc).add ((continuous_const.sub θ.continuous).mul (continuous_const.add sqc))
  have hball : ∀ x : R2, x ∈ Metric.ball c ρ ↔
      |x 0 - s0| < ρ ∧ m - sq (x 0) < x 1 ∧ x 1 < m + sq (x 0) := fun x => ball_iff_sq s0 m ρ hρ0 x
  have hopen : IsOpen D0 :=
    ((isOpen_lt (continuous_abs.comp (cont_c0.sub continuous_const)) continuous_const).inter
      ((isOpen_lt (continuous_const.sub (sqc.comp cont_c0)) cont_c1).inter
        (isOpen_lt cont_c1 (Tc.comp cont_c0))))
  refine ⟨D0, ⟨hopen, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- connected: image of a box
    set S : Set (ℝ × ℝ) := Ioo (s0 - ρ) (s0 + ρ) ×ˢ Ioo (0 : ℝ) 1
    set Φ : ℝ × ℝ → R2 := fun q => pt q.1 (m - sq q.1 + q.2 * (T q.1 - (m - sq q.1)))
    have hS : IsConnected S := (isConnected_Ioo (by linarith)).prod (isConnected_Ioo zero_lt_one)
    have hΦ : Continuous Φ := continuous_pt2.comp (continuous_fst.prodMk
      ((continuous_const.sub (sqc.comp continuous_fst)).add (continuous_snd.mul
        ((Tc.comp continuous_fst).sub (continuous_const.sub (sqc.comp continuous_fst))))))
    have himg : Φ '' S = D0 := by
      ext x
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have h1 : |q.1 - s0| < ρ := abs_lt.mpr ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
        have hgap : m - sq q.1 < T q.1 := by linarith [sqpos q.1 h1, Ttop q.1]
        refine ⟨by simpa [Φ, pt] using h1, ?_, ?_⟩
        · simp only [Φ, pt]; simp; nlinarith [hq2.1]
        · simp only [Φ, pt]; simp; nlinarith [hq2.2]
      · rintro ⟨h1, h2, h3⟩
        have hgap : 0 < T (x 0) - (m - sq (x 0)) := by linarith
        refine ⟨(x 0, (x 1 - (m - sq (x 0))) / (T (x 0) - (m - sq (x 0)))), ⟨?_, ?_⟩, ?_⟩
        · rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
        · constructor
          · exact div_pos (by linarith) hgap
          · rw [div_lt_one hgap]; linarith
        · simp only [Φ]
          rw [div_mul_cancel₀ _ hgap.ne']
          ext i; fin_cases i <;> simp [pt]
    rw [← himg]; exact hS.image Φ hΦ.continuousOn
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|s0| + ρ + (|m| + ρ + C0), fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_coords x).trans ?_
    have b0 : |x 0| ≤ |s0| + ρ := by
      have := abs_sub_abs_le_abs_sub (x 0) s0; linarith
    have b1 : |x 1| ≤ |m| + ρ + C0 := by
      have := sqρ (x 0); have := Tf (x 0); have := hC0 (x 0)
      have := le_abs_self (f (x 0)); have := neg_abs_le m; have := le_abs_self m
      rw [abs_le]; constructor <;> linarith
    linarith
  · intro p hp
    rw [hopen.frontier_eq] at hp
    obtain ⟨hpc, hpn⟩ := hp
    have hKc : IsClosed {x : R2 | |x 0 - s0| ≤ ρ ∧ m - sq (x 0) ≤ x 1 ∧ x 1 ≤ T (x 0)} :=
      (isClosed_le (continuous_abs.comp (cont_c0.sub continuous_const)) continuous_const).inter
        ((isClosed_le (continuous_const.sub (sqc.comp cont_c0)) cont_c1).inter
          (isClosed_le cont_c1 (Tc.comp cont_c0)))
    have hDK : D0 ⊆ {x : R2 | |x 0 - s0| ≤ ρ ∧ m - sq (x 0) ≤ x 1 ∧ x 1 ≤ T (x 0)} :=
      fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
    have hpK := closure_minimal hDK hKc hpc
    obtain ⟨k1, k2, k3⟩ := hpK
    have nb : |p 1 - m| ≤ sq (p 0) → ‖p - c‖ ≤ ρ := by
      intro h
      have hn : ‖p - c‖ ^ 2 = (p 0 - s0) ^ 2 + (p 1 - m) ^ 2 := by rw [norm_sq_R2]; simp [c, pt]
      have hs2 : sq (p 0) ^ 2 = ρ ^ 2 - (p 0 - s0) ^ 2 := by
        simp only [hsq]
        rw [Real.sq_sqrt]
        have : (p 0 - s0) ^ 2 ≤ ρ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
        linarith
      have : (p 1 - m) ^ 2 ≤ sq (p 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have : ‖p - c‖ ^ 2 ≤ ρ ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0.le two_ne_zero).mp this
    have circ : ∀ V : Set R2, IsOpen V → p ∈ V → (∀ x ∈ V, x ∈ D0 ↔ x ∈ Metric.ball c ρ) →
        ‖p - c‖ ≤ ρ → ∃ (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ) (g : ℝ → ℝ), 0 < r ∧ IsC2Lambda lam g ∧
          ∀ x ∈ Metric.ball p r, (x ∈ D0 ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)) := by
      intro V hV hpV hDV hle
      have heq : ‖p - c‖ = ρ := by
        refine le_antisymm hle (not_lt.mp fun hlt => hpn ?_)
        exact (hDV p hpV).mpr (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt)
      obtain ⟨Q, r, g, hr, hg, hrep⟩ := disc_rep c p ρ hρ0 heq lam hlam.1 hlam.2
      obtain ⟨r1, hr1, hsub⟩ := Metric.isOpen_iff.mp hV p hpV
      refine ⟨Q, min r r1, g, lt_min hr hr1, hg, fun x hx => ?_⟩
      rw [hDV x (hsub (Metric.ball_subset_ball (min_le_right _ _) hx))]
      exact hrep x (Metric.ball_subset_ball (min_le_left _ _) hx)
    by_cases B1 : 2 * δ + 1 < |p 0 - s0|
    · have hV : IsOpen {x : R2 | 2 * δ + 1 < |x 0 - s0|} :=
        isOpen_lt continuous_const (continuous_abs.comp (cont_c0.sub continuous_const))
      have hθ0 : ∀ t, 2 * δ + 1 < |t - s0| → θ t = 0 := fun t ht =>
        θ.zero_of_le_dist (by rw [Real.dist_eq]; exact ht.le)
      have hTt : ∀ t, 2 * δ + 1 < |t - s0| → T t = m + sq t := fun t ht => by
        simp only [hT, hθ0 t ht]; ring
      refine circ _ hV B1 (fun x hx => ?_) (nb ?_)
      · rw [hball x]; simp only [hD0, mem_setOf_eq, hTt (x 0) hx]
      · rw [hTt (p 0) B1] at k3; rw [abs_le]; constructor <;> linarith
    by_cases B2 : p 1 < m
    · have hV : IsOpen {x : R2 | x 1 < m} := isOpen_lt cont_c1 continuous_const
      refine circ _ hV B2 (fun x hx => ?_) (nb ?_)
      · have hx' : x 1 < m := hx
        rw [hball x]
        have := sq0 (x 0); have := Ttop (x 0)
        simp only [hD0, mem_setOf_eq]
        constructor
        · rintro ⟨a, b, -⟩; exact ⟨a, b, by linarith⟩
        · rintro ⟨a, b, -⟩; exact ⟨a, b, by linarith⟩
      · have := sq0 (p 0); rw [abs_le]; constructor <;> linarith
    push_neg at B1 B2
    -- the graph part
    have hp0 : |p 0 - s0| < ρ := by rw [hρ]; linarith
    have hp1 : p 1 = T (p 0) := by
      refine le_antisymm k3 (not_lt.mp fun hlt => hpn ⟨hp0, ?_, hlt⟩)
      linarith [sqpos _ hp0]
    have hV : IsOpen {x : R2 | |x 0 - s0| < 2 * δ + 3 / 2 ∧ m - sq (x 0) < x 1} :=
      (isOpen_lt (continuous_abs.comp (cont_c0.sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_const.sub (sqc.comp cont_c0)) cont_c1)
    have hpV : p ∈ {x : R2 | |x 0 - s0| < 2 * δ + 3 / 2 ∧ m - sq (x 0) < x 1} :=
      ⟨by linarith, by linarith [sqpos _ hp0]⟩
    have hTTg : ∀ t, |t - s0| < 2 * δ + 3 / 2 → T t = Tg t := fun t ht => by
      have : χ t = 1 := χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht.le)
      simp only [hT, hTg, this, one_mul]
    obtain ⟨r1, hr1, hsub⟩ := Metric.isOpen_iff.mp hV p hpV
    -- regularity of the graph function
    have hθC : C2B lam (fun t => θ t) := C2B.of_smooth hlam.1 hlam.2 θ.contDiff (|s0| + (2 * δ + 1)) 0
      (fun t ht => θ.zero_of_le_dist (by
        rw [Real.dist_eq]; have := abs_sub_abs_le_abs_sub t s0; show 2 * δ + 1 ≤ |t - s0|; linarith))
    have hχC : C2B lam (fun t => χ t * sq t) :=
      C2B.of_smooth hlam.1 hlam.2 (contDiff_bump_mul_sqrt s0 ρ χ (by show 2 * δ + 7 / 4 < ρ; rw [hρ]; linarith))
        (|s0| + (2 * δ + 7 / 4)) 0 (fun t ht => by
          rw [χ.zero_of_le_dist (by
            rw [Real.dist_eq]; have := abs_sub_abs_le_abs_sub t s0; show 2 * δ + 7 / 4 ≤ |t - s0|; linarith),
            zero_mul])
    have hfC := C2B.of_f hf hf'
    have hB := C2B.add hlam.1 hlam.2 (C2B.const lam m) hχC
    have hE := C2B.add hlam.1 hlam.2 (C2B.mul hlam.1 hlam.2 hθC hfC)
      (C2B.add hlam.1 hlam.2 hB (C2B.mul hlam.1 hlam.2 (C2B.const lam (-1)) (C2B.mul hlam.1 hlam.2 hθC hB)))
    have hTgE : Tg = fun t => θ t * f t + ((m + χ t * sq t) + (-1) * (θ t * (m + χ t * sq t))) := by
      funext t; simp only [hTg]; ring
    have hTgC : C2B lam Tg := by rw [hTgE]; exact hE
    refine ⟨LinearIsometryEquiv.refl ℝ R2, r1, fun t => Tg (p 0 + t) - p 1, hr1,
      (hTgC.shift (p 0) (p 1)).isC2Lambda, fun x hx => ?_⟩
    obtain ⟨hx0, hx1⟩ := hsub hx
    simp only [LinearIsometryEquiv.coe_refl, id, PiLp.sub_apply, add_sub_cancel]
    rw [← hTTg (x 0) hx0]
    simp only [hD0, mem_setOf_eq]
    constructor
    · rintro ⟨-, -, h⟩; linarith
    · intro h; exact ⟨by rw [hρ]; linarith, hx1, by linarith⟩
  · rintro x ⟨hx1, hx2⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx1
    have hx2' : x 1 < f (x 0) := hx2
    have e0 : (x - gpt f s0) 0 = x 0 - s0 := by simp [gpt, pt]
    have e1 : (x - gpt f s0) 1 = x 1 - f s0 := by simp [gpt, pt]
    have a0 := (abs_coord_le'' (x - gpt f s0) 0).trans_lt hx1
    have a1 := (abs_coord_le'' (x - gpt f s0) 1).trans_lt hx1
    rw [e0] at a0; rw [e1] at a1
    have hθ1 : θ (x 0) = 1 := θ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact a0.le)
    have hTx : T (x 0) = f (x 0) := by simp only [hT, hθ1]; ring
    refine ⟨by rw [hρ]; linarith, ?_, by rw [hTx]; exact hx2'⟩
    have := sq0 (x 0); have := neg_abs_le (f s0); have := hC0 s0
    rw [abs_lt] at a1
    rw [hm, hρ]; linarith
  · intro x hx
    exact lt_of_lt_of_le hx.2.2 (Tf _)
