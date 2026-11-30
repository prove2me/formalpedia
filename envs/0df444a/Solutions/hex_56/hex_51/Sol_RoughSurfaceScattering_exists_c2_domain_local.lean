-- Prove2me | solution 1 for RoughSurfaceScattering.exists_c2_domain_local
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T04:52:21.639727+00:00
-- url     : https://prove2.me/submissions/8874ed27-beb2-4c7a-a158-be829c6749ec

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

theorem ec2 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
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


/-- A `C^{2,λ}` domain between the lower arc of the circle `|x-(s0,m)| = ρ` and a curve `T` that equals
`F` near `s0` and the upper arc near the ends. -/
theorem graph_disc_domain (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1) (F : ℝ → ℝ) (hFC : C2B lam F)
    (s0 m ρ L1 L2 L3 L4 : ℝ) (h1 : 0 < L1) (h12 : L1 < L2) (h23 : L2 < L3) (h34 : L3 < L4)
    (h4 : L4 < ρ)
    (hF1 : ∀ t, |t - s0| ≤ ρ → L1 < |t - s0| → m + Real.sqrt (ρ ^ 2 - (t - s0) ^ 2) ≤ F t)
    (hF2 : ∀ t, |t - s0| ≤ ρ → m ≤ F t) :
    ∃ T : ℝ → ℝ, Continuous T ∧ (∀ t, |t - s0| ≤ L1 → T t = F t) ∧
      (∀ t, |t - s0| ≤ ρ → T t ≤ F t) ∧
      (∀ t, T t ≤ F t ∨ T t ≤ m + Real.sqrt (ρ ^ 2 - (t - s0) ^ 2)) ∧
      IsC2LambdaDomain lam {x : R2 | |x 0 - s0| < ρ ∧
        m - Real.sqrt (ρ ^ 2 - (x 0 - s0) ^ 2) < x 1 ∧ x 1 < T (x 0)} := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨⟨BF, hBF⟩, -⟩ := hFC.2.1
  have Fc : Continuous F := hFC.1.continuous
  let θ : ContDiffBump s0 := ⟨L1, L2, h1, h12⟩
  let χ : ContDiffBump s0 := ⟨L3, L4, by linarith, h34⟩
  set sq : ℝ → ℝ := fun t => Real.sqrt (ρ ^ 2 - (t - s0) ^ 2) with hsq
  set T : ℝ → ℝ := fun t => θ t * F t + (1 - θ t) * (m + sq t) with hT
  set Tg : ℝ → ℝ := fun t => θ t * F t + (1 - θ t) * (m + χ t * sq t) with hTg
  set c : R2 := pt s0 m with hc
  set D0 : Set R2 := {x : R2 | |x 0 - s0| < ρ ∧ m - sq (x 0) < x 1 ∧ x 1 < T (x 0)} with hD0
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
  have θ1 : ∀ t, |t - s0| ≤ L1 → θ t = 1 := fun t ht =>
    θ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht)
  have TF1 : ∀ t, |t - s0| ≤ L1 → T t = F t := fun t ht => by simp only [hT, θ1 t ht]; ring
  have Tm : ∀ t, |t - s0| ≤ ρ → m ≤ T t := fun t ht => by
    simp only [hT]; nlinarith [θ01 t, hF2 t ht, sq0 t]
  have Tf : ∀ t, |t - s0| ≤ ρ → T t ≤ F t := fun t ht => by
    by_cases h : |t - s0| ≤ L1
    · rw [TF1 t h]
    · push_neg at h
      simp only [hT]; nlinarith [θ01 t, hF1 t ht h]
  have Tmax : ∀ t, T t ≤ F t ∨ T t ≤ m + sq t := fun t => by
    rcases le_total (F t) (m + sq t) with h | h
    · right; simp only [hT]; nlinarith [θ01 t]
    · left; simp only [hT]; nlinarith [θ01 t]
  have sqc : Continuous sq :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
  have Tc : Continuous T := by
    simp only [hT]
    exact (θ.continuous.mul Fc).add ((continuous_const.sub θ.continuous).mul (continuous_const.add sqc))
  have hball : ∀ x : R2, x ∈ Metric.ball c ρ ↔
      |x 0 - s0| < ρ ∧ m - sq (x 0) < x 1 ∧ x 1 < m + sq (x 0) := fun x => ball_iff_sq s0 m ρ hρ0 x
  have hopen : IsOpen D0 :=
    ((isOpen_lt (continuous_abs.comp (cont_c0.sub continuous_const)) continuous_const).inter
      ((isOpen_lt (continuous_const.sub (sqc.comp cont_c0)) cont_c1).inter
        (isOpen_lt cont_c1 (Tc.comp cont_c0))))
  refine ⟨T, Tc, TF1, Tf, Tmax, ?_⟩
  show IsC2LambdaDomain lam D0
  refine ⟨hopen, ?_, ?_, ?_⟩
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
        have hgap : m - sq q.1 < T q.1 := by linarith [sqpos q.1 h1, Tm q.1 h1.le]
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
    refine ⟨|s0| + ρ + (|m| + ρ + |BF|), fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_coords x).trans ?_
    have b0 : |x 0| ≤ |s0| + ρ := by
      have := abs_sub_abs_le_abs_sub (x 0) s0; linarith
    have b1 : |x 1| ≤ |m| + ρ + |BF| := by
      have := sqρ (x 0); have := hBF (x 0); have := le_abs_self BF; have := abs_nonneg BF
      have := le_abs_self (F (x 0)); have := neg_abs_le m; have := le_abs_self m
      rw [abs_le]; constructor
      · linarith
      · rcases Tmax (x 0) with h | h <;> linarith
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
    by_cases B1 : L2 < |p 0 - s0|
    · have hV : IsOpen {x : R2 | L2 < |x 0 - s0|} :=
        isOpen_lt continuous_const (continuous_abs.comp (cont_c0.sub continuous_const))
      have hθ0 : ∀ t, L2 < |t - s0| → θ t = 0 := fun t ht =>
        θ.zero_of_le_dist (by rw [Real.dist_eq]; exact ht.le)
      have hTt : ∀ t, L2 < |t - s0| → T t = m + sq t := fun t ht => by
        simp only [hT, hθ0 t ht]; ring
      refine circ _ hV B1 (fun x hx => ?_) (nb ?_)
      · rw [hball x]; simp only [hD0, mem_setOf_eq, hTt (x 0) hx]
      · rw [hTt (p 0) B1] at k3; rw [abs_le]; constructor <;> linarith
    by_cases B2 : p 1 < m
    · have hV : IsOpen {x : R2 | x 1 < m} := isOpen_lt cont_c1 continuous_const
      refine circ _ hV B2 (fun x hx => ?_) (nb ?_)
      · have hx' : x 1 < m := hx
        rw [hball x]
        have := sq0 (x 0)
        simp only [hD0, mem_setOf_eq]
        constructor
        · rintro ⟨a, b, -⟩; exact ⟨a, b, by linarith⟩
        · rintro ⟨a, b, -⟩; exact ⟨a, b, by linarith [Tm (x 0) a.le]⟩
      · have := sq0 (p 0); rw [abs_le]; constructor <;> linarith
    push_neg at B1 B2
    -- the graph part
    have hp0 : |p 0 - s0| < ρ := by linarith
    have hp1 : p 1 = T (p 0) := by
      refine le_antisymm k3 (not_lt.mp fun hlt => hpn ⟨hp0, ?_, hlt⟩)
      linarith [sqpos _ hp0]
    have hV : IsOpen {x : R2 | |x 0 - s0| < L3 ∧ m - sq (x 0) < x 1} :=
      (isOpen_lt (continuous_abs.comp (cont_c0.sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_const.sub (sqc.comp cont_c0)) cont_c1)
    have hpV : p ∈ {x : R2 | |x 0 - s0| < L3 ∧ m - sq (x 0) < x 1} :=
      ⟨by linarith, by linarith [sqpos _ hp0]⟩
    have hTTg : ∀ t, |t - s0| < L3 → T t = Tg t := fun t ht => by
      have : χ t = 1 := χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht.le)
      simp only [hT, hTg, this, one_mul]
    obtain ⟨r1, hr1, hsub⟩ := Metric.isOpen_iff.mp hV p hpV
    -- regularity of the graph function
    have hθC : C2B lam (fun t => θ t) := C2B.of_smooth hlam.1 hlam.2 θ.contDiff (|s0| + L2) 0
      (fun t ht => θ.zero_of_le_dist (by
        rw [Real.dist_eq]; have := abs_sub_abs_le_abs_sub t s0; show L2 ≤ |t - s0|; linarith))
    have hχC : C2B lam (fun t => χ t * sq t) :=
      C2B.of_smooth hlam.1 hlam.2 (contDiff_bump_mul_sqrt s0 ρ χ (by show L4 < ρ; exact h4))
        (|s0| + L4) 0 (fun t ht => by
          rw [χ.zero_of_le_dist (by
            rw [Real.dist_eq]; have := abs_sub_abs_le_abs_sub t s0; show L4 ≤ |t - s0|; linarith),
            zero_mul])
    have hfC := hFC
    have hB := C2B.add hlam.1 hlam.2 (C2B.const lam m) hχC
    have hE := C2B.add hlam.1 hlam.2 (C2B.mul hlam.1 hlam.2 hθC hfC)
      (C2B.add hlam.1 hlam.2 hB (C2B.mul hlam.1 hlam.2 (C2B.const lam (-1)) (C2B.mul hlam.1 hlam.2 hθC hB)))
    have hTgE : Tg = fun t => θ t * F t + ((m + χ t * sq t) + (-1) * (θ t * (m + χ t * sq t))) := by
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
    · intro h; exact ⟨by linarith, hx1, by linarith⟩


lemma HolB.comp_lip {α : ℝ} (hα : 0 < α) {g u : ℝ → ℝ} (hg : HolB α g) (L : ℝ) (hL : 0 ≤ L)
    (hu : ∀ s t, |u s - u t| ≤ L * |s - t|) : HolB α (fun t => g (u t)) := by
  obtain ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ := hg
  have hC0 : ∀ s t, 0 ≤ C * |s - t| ^ α := fun s t => (abs_nonneg _).trans (hC s t)
  refine ⟨⟨B, fun t => hB _⟩, ⟨|C| * L ^ α, fun s t => ?_⟩⟩
  calc |g (u s) - g (u t)| ≤ C * |u s - u t| ^ α := hC _ _
    _ ≤ |C| * |u s - u t| ^ α := by gcongr; exact le_abs_self C
    _ ≤ |C| * (L * |s - t|) ^ α := by gcongr; exact hu s t
    _ = |C| * L ^ α * |s - t| ^ α := by rw [Real.mul_rpow hL (abs_nonneg _)]; ring

lemma HolB.inv' {α : ℝ} {u : ℝ → ℝ} (hu : HolB α u) (c : ℝ) (hc : 0 < c) (hcu : ∀ t, c ≤ u t) :
    HolB α (fun t => (u t)⁻¹) := by
  obtain ⟨-, ⟨C, hC⟩⟩ := hu
  refine ⟨⟨c⁻¹, fun t => ?_⟩, ⟨C / c ^ 2, fun s t => ?_⟩⟩
  · have := hcu t
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_anti₀ hc this
  · have hs := hcu s; have ht := hcu t
    have hus : 0 < u s := by linarith
    have hut : 0 < u t := by linarith
    have e : (u s)⁻¹ - (u t)⁻¹ = (u t - u s) / (u s * u t) := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hus hut), abs_sub_comm]
    have hp : 0 ≤ |s - t| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    have hcc : c ^ 2 ≤ u s * u t := by nlinarith
    calc |u s - u t| / (u s * u t) ≤ C * |s - t| ^ α / (u s * u t) := by gcongr; exact hC s t
      _ ≤ C * |s - t| ^ α / c ^ 2 := by
          apply div_le_div_of_nonneg_left ((abs_nonneg _).trans (hC s t)) (by positivity) hcc
      _ = C / c ^ 2 * |s - t| ^ α := by ring

section inverse
variable (a : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (c : ℝ) (hc : 0 < c) (hca : ∀ t, c ≤ deriv a t)
include ha hc hca

lemma surj_of_deriv_ge : Function.Surjective a := by
  have hd := (c2_deriv ha).1
  have hmono : Monotone (fun t => a t - c * t) := by
    apply monotone_of_deriv_nonneg ((hd.sub (differentiable_id.const_mul c)))
    intro t
    rw [deriv_sub (hd t) ((differentiable_id.const_mul c) t), deriv_const_mul _ differentiable_id.differentiableAt]
    simp; linarith [hca t]
  intro y
  set t1 := (y - a 0) / c
  have ht1 : c * t1 = y - a 0 := by simp only [t1]; field_simp
  have hcont := hd.continuous
  rcases le_total (a 0) y with h | h
  · have h0 : (0 : ℝ) ≤ t1 := div_nonneg (by linarith) hc.le
    have := hmono h0
    simp only at this
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 t1 hcont ⟨h, by linarith⟩
    exact ⟨t, ht⟩
  · have h0 : t1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    have := hmono h0
    simp only at this
    obtain ⟨t, ht⟩ := intermediate_value_univ t1 0 hcont ⟨by linarith, h⟩
    exact ⟨t, ht⟩

/-- the inverse function -/
noncomputable def ainv : ℝ → ℝ :=
  (StrictMono.orderIsoOfSurjective a (strictMono_of_deriv_pos fun t => by linarith [hca t])
    (surj_of_deriv_ge a ha c hc hca)).symm

lemma a_ainv (y : ℝ) : a (ainv a ha c hc hca y) = y :=
  (StrictMono.orderIsoOfSurjective a _ (surj_of_deriv_ge a ha c hc hca)).apply_symm_apply y

lemma ainv_a (t : ℝ) : ainv a ha c hc hca (a t) = t :=
  (StrictMono.orderIsoOfSurjective a _ (surj_of_deriv_ge a ha c hc hca)).symm_apply_apply t

lemma continuous_ainv : Continuous (ainv a ha c hc hca) :=
  (StrictMono.orderIsoOfSurjective a _ (surj_of_deriv_ge a ha c hc hca)).symm.continuous

lemma hasDerivAt_ainv (y : ℝ) :
    HasDerivAt (ainv a ha c hc hca) (deriv a (ainv a ha c hc hca y))⁻¹ y := by
  have hd := (c2_deriv ha).1
  refine HasDerivAt.of_local_left_inverse (continuous_ainv a ha c hc hca).continuousAt
    (hd _).hasDerivAt (by linarith [hca (ainv a ha c hc hca y)]) ?_
  exact Eventually.of_forall fun z => a_ainv a ha c hc hca z

lemma deriv_ainv : deriv (ainv a ha c hc hca) = fun y => (deriv a (ainv a ha c hc hca y))⁻¹ := by
  funext y; exact (hasDerivAt_ainv a ha c hc hca y).deriv

lemma ainv_lip (s t : ℝ) : |ainv a ha c hc hca s - ainv a ha c hc hca t| ≤ c⁻¹ * |s - t| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ainv a ha c hc hca)
    (fun x _ => (hasDerivAt_ainv a ha c hc hca x).differentiableAt) (C := c⁻¹) (fun x _ => by
      rw [deriv_ainv, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hca (ainv a ha c hc hca x)])]
      exact inv_anti₀ hc (hca _)) (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

lemma contDiff_ainv : ContDiff ℝ 2 (ainv a ha c hc hca) := by
  have hD : Differentiable ℝ (ainv a ha c hc hca) := fun y => (hasDerivAt_ainv a ha c hc hca y).differentiableAt
  have hd1 := (c2_deriv ha).2
  have h1 : ContDiff ℝ 1 (ainv a ha c hc hca) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hD, ?_⟩
    rw [deriv_ainv]
    exact (hd1.continuous.comp (continuous_ainv a ha c hc hca)).inv₀ fun y =>
      ne_of_gt (by simp only [Function.comp_apply]; linarith [hca (ainv a ha c hc hca y)])
  show ContDiff ℝ (1 + 1) _
  refine contDiff_succ_iff_deriv.mpr ⟨hD, by simp, ?_⟩
  rw [deriv_ainv]
  exact (hd1.comp h1).inv fun y => ne_of_gt (by
    simp only [Function.comp_apply]; linarith [hca (ainv a ha c hc hca y)])
end inverse

lemma C2B.comp_ainv {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (a : ℝ → ℝ) (ha : ContDiff ℝ 2 a)
    (c : ℝ) (hc : 0 < c) (hca : ∀ t, c ≤ deriv a t) (ha1 : HolB 1 (deriv a))
    (ha2 : HolB lam (deriv (deriv a))) {g : ℝ → ℝ} (hg : C2B lam g) :
    C2B lam (fun y => g (ainv a ha c hc hca y)) := by
  set ai := ainv a ha c hc hca with hai
  obtain ⟨cg, g0, g1, g2⟩ := hg
  have hD : Differentiable ℝ ai := fun y => (hasDerivAt_ainv a ha c hc hca y).differentiableAt
  have hlip := ainv_lip a ha c hc hca
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have da := deriv_ainv a ha c hc hca
  set dai : ℝ → ℝ := fun y => (deriv a (ai y))⁻¹ with hdai
  have dai1 : HolB 1 dai := (ha1.comp_lip one_pos c⁻¹ hc' hlip).inv' c hc (fun t => hca _)
  obtain ⟨dg, cg'⟩ := c2_deriv cg
  obtain ⟨dA, cA'⟩ := c2_deriv ha
  have dA' := cA'.differentiable one_ne_zero
  have dg' := cg'.differentiable one_ne_zero
  -- second derivative of the inverse
  have hdd : ∀ y, HasDerivAt dai (-(deriv (deriv a) (ai y) * dai y) / (deriv a (ai y)) ^ 2) y := by
    intro y
    have hu : HasDerivAt (fun y => deriv a (ai y)) (deriv (deriv a) (ai y) * dai y) y := by
      exact (dA' (ai y)).hasDerivAt.comp y (hasDerivAt_ainv a ha c hc hca y)
    exact hu.inv (by linarith [hca (ai y)])
  set ddai : ℝ → ℝ := fun y => -(deriv (deriv a) (ai y)) * (dai y * dai y * dai y) with hddai
  have hdd' : deriv dai = ddai := by
    funext y; rw [(hdd y).deriv]; simp only [hddai, hdai]
    have : deriv a (ai y) ≠ 0 := by linarith [hca (ai y)]
    field_simp
  have ddai1 : HolB lam ddai := by
    have h2 := ha2.comp_lip hl0 c⁻¹ hc' hlip
    have h3 := dai1.of_one hl0 hl1
    have := ((HolB.const lam (-1)).mul h2).mul ((h3.mul h3).mul h3)
    convert this using 1
    funext y; simp only [hddai]; ring
  have d1 : deriv (fun y => g (ai y)) = fun y => deriv g (ai y) * dai y := by
    funext y
    exact ((dg (ai y)).hasDerivAt.comp y (hasDerivAt_ainv a ha c hc hca y)).deriv
  have d2 : deriv (deriv (fun y => g (ai y))) =
      fun y => deriv (deriv g) (ai y) * dai y * dai y + deriv g (ai y) * ddai y := by
    rw [d1]; funext y
    have h1 : HasDerivAt (fun y => deriv g (ai y)) (deriv (deriv g) (ai y) * dai y) y := by
      exact (dg' (ai y)).hasDerivAt.comp y (hasDerivAt_ainv a ha c hc hca y)
    have h2 : HasDerivAt dai (ddai y) y := by rw [← hdd']; exact (hdd y).differentiableAt.hasDerivAt
    exact (h1.mul h2).deriv
  refine ⟨cg.comp (contDiff_ainv a ha c hc hca), g0.comp_lip one_pos c⁻¹ hc' hlip, ?_, ?_⟩
  · rw [d1]; exact (g1.comp_lip one_pos c⁻¹ hc' hlip).mul dai1
  · rw [d2]
    exact (((g2.comp_lip hl0 c⁻¹ hc' hlip).mul (dai1.of_one hl0 hl1)).mul (dai1.of_one hl0 hl1)).add
      (((g1.comp_lip one_pos c⁻¹ hc' hlip).of_one hl0 hl1).mul ddai1)


/-- the transfer of `IsC2LambdaDomain` along `x ↦ R (x - x0)` -/
lemma isC2LambdaDomain_preimage (lam : ℝ) (E : Set R2) (hE : IsC2LambdaDomain lam E)
    (R : R2 ≃ₗᵢ[ℝ] R2) (x0 : R2) :
    IsC2LambdaDomain lam {x : R2 | R (x - x0) ∈ E} := by
  set Φ : R2 ≃ₜ R2 := (Homeomorph.subRight x0).trans R.toHomeomorph with hΦ
  have hΦa : ∀ x, Φ x = R (x - x0) := fun x => rfl
  have hD : {x : R2 | R (x - x0) ∈ E} = Φ ⁻¹' E := by ext x; simp [hΦa]
  obtain ⟨ho, hc, hb, hfr⟩ := hE
  rw [hD]
  refine ⟨ho.preimage Φ.continuous, ?_, ?_, ?_⟩
  · have : Φ ⁻¹' E = Φ.symm '' E := (congrFun Φ.image_symm E).symm
    rw [this]; exact hc.image _ Φ.symm.continuous.continuousOn
  · obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨C + ‖x0‖, fun x hx => ?_⟩
    have := hC hx
    rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
    rw [hΦa, LinearIsometryEquiv.norm_map] at this
    calc ‖x‖ = ‖(x - x0) + x0‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x0‖ + ‖x0‖ := norm_add_le _ _
      _ ≤ C + ‖x0‖ := by linarith
  · intro p hp
    rw [← Φ.preimage_frontier] at hp
    obtain ⟨Q, r, g, hr, hg, hrep⟩ := hfr (Φ p) hp
    refine ⟨R.trans Q, r, g, hr, hg, fun x hx => ?_⟩
    have hx' : Φ x ∈ Metric.ball (Φ p) r := by
      rw [Metric.mem_ball, dist_eq_norm, hΦa, hΦa, ← map_sub,
        show x - x0 - (p - x0) = x - p by abel, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hx
    have e : Φ x - Φ p = R (x - p) := by
      rw [hΦa, hΦa, ← map_sub, show x - x0 - (p - x0) = x - p by abel]
    have := hrep (Φ x) hx'
    rw [e] at this
    simpa using this

set_option maxHeartbeats 1000000 in
/-- the modification `h = θ₀ (f - ℓ)` with small derivative -/
lemma mod_exists (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
    (hf' : IsC2Lambda lam f) (s0 : ℝ) :
    ∃ ε > (0 : ℝ), ∃ h : ℝ → ℝ, C2B lam h ∧ h s0 = 0 ∧ deriv h s0 = 0 ∧
      (∀ t, |deriv h t| ≤ 1 / 2) ∧
      (∀ t, |t - s0| ≤ ε → h t = f t - (f s0 + deriv f s0 * (t - s0))) := by
  obtain ⟨hd, -, -, -, ⟨L, hL⟩⟩ := id hf
  have hL0 : ∀ s t, |deriv f s - deriv f t| ≤ |L| * |s - t| := fun s t => by
    have := hL s t; rw [Real.rpow_one] at this
    exact this.trans (by gcongr; exact le_abs_self L)
  set k := deriv f s0
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβc : ContDiff ℝ 3 β := β.contDiff
  have hβ0 : ∀ u, 2 ≤ |u| → β u = 0 := fun u hu => β.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hu)
  have hβ1 : ∀ u, |u| ≤ 1 → β u = 1 := fun u hu =>
    β.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)
  obtain ⟨Cβ, hCβ⟩ := bdd_of_compact_support (g := deriv β)
    ((hβc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_deriv le_rfl) 2
    (deriv_zero_of_const_on (isOpen_lt continuous_const continuous_abs)
      fun u (hu : 2 < |u|) => hβ0 u hu.le)
  set ε : ℝ := 1 / (16 * (|L| + 1) * (|Cβ| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set θ0 : ℝ → ℝ := fun t => β ((t - s0) / ε) with hθ0
  have θc : ContDiff ℝ 3 θ0 := hβc.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have θ01 : ∀ t, 0 ≤ θ0 t ∧ θ0 t ≤ 1 := fun t => ⟨β.nonneg, β.le_one⟩
  have θ1 : ∀ t, |t - s0| ≤ ε → θ0 t = 1 := fun t ht => hβ1 _ (by
    rw [abs_div, abs_of_pos hε0, div_le_one hε0]; exact ht)
  have θ0z : ∀ t, 2 * ε ≤ |t - s0| → θ0 t = 0 := fun t ht => hβ0 _ (by
    rw [abs_div, abs_of_pos hε0, le_div_iff₀ hε0]; linarith)
  have hθd : ∀ t, HasDerivAt θ0 (deriv β ((t - s0) / ε) * (1 / ε)) t := fun t => by
    have h1 : HasDerivAt (fun t => (t - s0) / ε) (1 / ε) t := ((hasDerivAt_id t).sub_const s0).div_const ε
    exact ((hβc.differentiable (by norm_num)) _).hasDerivAt.comp t h1
  have θdb : ∀ t, |deriv θ0 t| ≤ |Cβ| / ε := fun t => by
    rw [(hθd t).deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ε)]
    have := (hCβ ((t - s0) / ε)).trans (le_abs_self Cβ)
    calc |deriv β ((t - s0) / ε)| * (1 / ε) ≤ |Cβ| * (1 / ε) := by gcongr
      _ = |Cβ| / ε := by ring
  set ℓ : ℝ → ℝ := fun t => f s0 + k * (t - s0) with hℓ
  set h : ℝ → ℝ := fun t => θ0 t * (f t - ℓ t) with hh
  -- regularity
  have hθC : C2B lam θ0 := C2B.of_smooth hlam.1 hlam.2 θc (|s0| + 2 * ε) 0 fun t ht => θ0z t (by
    have := abs_sub_abs_le_abs_sub t s0; linarith)
  have hθℓ : C2B lam (fun t => θ0 t * ℓ t) := C2B.of_smooth hlam.1 hlam.2
    (θc.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    (|s0| + 2 * ε) 0 fun t ht => by
      rw [θ0z t (by have := abs_sub_abs_le_abs_sub t s0; linarith), zero_mul]
  have hfC := C2B.of_f hf hf'
  have hC : C2B lam h := by
    have := C2B.add hlam.1 hlam.2 (C2B.mul hlam.1 hlam.2 hθC hfC)
      (C2B.mul hlam.1 hlam.2 (C2B.const lam (-1)) hθℓ)
    convert this using 1
    funext t; simp only [hh]; ring
  have hℓd : ∀ t, HasDerivAt ℓ k t := fun t => by
    exact ((((hasDerivAt_id t).sub_const s0).const_mul k).const_add (f s0)).congr_deriv (by simp)
  have hhd : ∀ t, HasDerivAt h (deriv θ0 t * (f t - ℓ t) + θ0 t * (deriv f t - k)) t := fun t => by
    have := (hθd t).mul ((hd t).hasDerivAt.sub (hℓd t))
    rw [← (hθd t).deriv] at this
    exact this
  have hs0 : f s0 - ℓ s0 = 0 := by simp [hℓ]
  refine ⟨ε, hε0, h, hC, by simp [hh, hs0], ?_, ?_, ?_⟩
  · rw [(hhd s0).deriv, hs0]; simp [k]
  · intro t
    by_cases ht : 2 * ε < |t - s0|
    · have hV : IsOpen {u : ℝ | 2 * ε < |u - s0|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      have := deriv_zero_of_const_on hV (g := h) (c := 0) (fun u hu => by
        simp only [hh]; rw [θ0z u (le_of_lt hu), zero_mul]) t ht
      rw [this, abs_zero]; norm_num
    · push_neg at ht
      rw [(hhd t).deriv]
      -- |f t - ℓ t| ≤ |L| |t - s0|^2
      have hfl : |f t - ℓ t| ≤ |L| * |t - s0| * |t - s0| := by
        have := (convex_uIcc s0 t).norm_image_sub_le_of_norm_deriv_le (f := fun u => f u - ℓ u)
          (fun u _ => ((hd u).hasDerivAt.sub (hℓd u)).differentiableAt) (C := |L| * |t - s0|)
          (fun u hu => by
            rw [show deriv (fun u => f u - ℓ u) u = deriv f u - k from
              ((hd u).hasDerivAt.sub (hℓd u)).deriv, Real.norm_eq_abs]
            exact (hL0 u s0).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) (abs_nonneg L)))
          left_mem_uIcc right_mem_uIcc
        simp only [Real.norm_eq_abs, hs0, sub_zero] at this
        exact this
      have h1 : |deriv θ0 t * (f t - ℓ t)| ≤ |Cβ| / ε * (|L| * (2 * ε) * (2 * ε)) := by
        rw [abs_mul]
        have : |L| * |t - s0| * |t - s0| ≤ |L| * (2 * ε) * (2 * ε) := by
          have := abs_nonneg (t - s0); gcongr
        exact mul_le_mul (θdb t) (hfl.trans this) (abs_nonneg _) (by positivity)
      have h2 : |θ0 t * (deriv f t - k)| ≤ |L| * (2 * ε) := by
        rw [abs_mul, abs_of_nonneg (θ01 t).1]
        have := hL0 t s0
        calc θ0 t * |deriv f t - k| ≤ 1 * |deriv f t - k| := by
              gcongr; exact (θ01 t).2
          _ ≤ |L| * (2 * ε) := by rw [one_mul]; exact this.trans (by gcongr)
      have e1 : |Cβ| / ε * (|L| * (2 * ε) * (2 * ε)) = 4 * |Cβ| * |L| * ε := by field_simp; ring
      have key : 4 * |Cβ| * |L| * ε + |L| * (2 * ε) ≤ 1 / 2 := by
        have hA : 0 ≤ |Cβ| := abs_nonneg _
        have hB : 0 ≤ |L| := abs_nonneg _
        have : 16 * (|L| + 1) * (|Cβ| + 1) * ε = 1 := by rw [hε]; field_simp
        nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hε0.le, mul_nonneg hB hε0.le,
          mul_nonneg hA hε0.le]
      calc |deriv θ0 t * (f t - ℓ t) + θ0 t * (deriv f t - k)|
          ≤ |deriv θ0 t * (f t - ℓ t)| + |θ0 t * (deriv f t - k)| := abs_add_le _ _
        _ ≤ 4 * |Cβ| * |L| * ε + |L| * (2 * ε) := by rw [← e1]; exact add_le_add h1 h2
        _ ≤ 1 / 2 := key
  · intro t ht
    simp only [hh, hℓ, θ1 t ht, one_mul, k]

set_option maxHeartbeats 1000000 in
lemma rot_graph (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
    (hf' : IsC2Lambda lam f) (s0 : ℝ) :
    ∃ ε > (0 : ℝ), ∃ (K : ℝ) (ft : ℝ → ℝ) (Rot : R2 ≃ₗᵢ[ℝ] R2), 0 ≤ K ∧ C2B lam ft ∧
      (∀ y, |ft y| ≤ K * y ^ 2) ∧
      ∀ x : R2, |x 0 - s0| ≤ ε →
        (x 1 < f (x 0) ↔ (Rot (x - gpt f s0)) 1 < ft ((Rot (x - gpt f s0)) 0)) := by
  obtain ⟨ε, hε, h, hC, h0, hd0, hdb, heq⟩ := mod_exists f hf lam hlam hf' s0
  set k := deriv f s0 with hk
  set κ := Real.sqrt (1 + k ^ 2) with hκ
  have hκsq : κ ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hκ1 : 1 ≤ κ := by rw [hκ, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg k]
  have hκ0 : 0 < κ := by linarith
  set cs := 1 / κ with hcsd
  set sn := k / κ with hsnd
  have hcsκ : cs * κ = 1 := by rw [hcsd]; field_simp
  have hsnκ : sn * κ = k := by rw [hsnd]; field_simp
  have hcs : (-sn) ^ 2 + cs ^ 2 = 1 := by
    rw [hcsd, hsnd]; field_simp; linarith [hκsq]
  have hsn1 : |sn| ≤ 1 := by
    rw [hsnd, abs_div, abs_of_pos hκ0, div_le_one hκ0]
    have : |k| ^ 2 ≤ κ ^ 2 := by rw [sq_abs, hκsq]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hκ0.le two_ne_zero).mp this
  have hcsk : cs + sn * k = κ := by
    have : κ * (cs + sn * k) = κ * κ := by
      have e : κ * (cs + sn * k) = cs * κ + (sn * κ) * k := by ring
      rw [e, hcsκ, hsnκ]; nlinarith [hκsq]
    exact mul_left_cancel₀ hκ0.ne' this
  obtain ⟨hc2, -, hh1, hh2⟩ := id hC
  obtain ⟨dh, ch'⟩ := c2_deriv hc2
  have dh' := ch'.differentiable one_ne_zero
  set A : ℝ → ℝ := fun t => κ * (t - s0) + sn * h t with hA
  have hAc2 : ContDiff ℝ 2 A := (contDiff_const.mul (contDiff_id.sub contDiff_const)).add (contDiff_const.mul hc2)
  have hAd : ∀ t, HasDerivAt A (κ + sn * deriv h t) t := fun t => by
    have := (((hasDerivAt_id t).sub_const s0).const_mul κ).add ((dh t).hasDerivAt.const_mul sn)
    exact this.congr_deriv (by simp)
  have hAd' : deriv A = fun t => κ + sn * deriv h t := funext fun t => (hAd t).deriv
  have hAc : ∀ t, 1 / 2 ≤ deriv A t := fun t => by
    rw [hAd']
    have := hdb t
    have : |sn * deriv h t| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg sn, abs_nonneg (deriv h t)]
    have := neg_abs_le (sn * deriv h t)
    show 1 / 2 ≤ κ + sn * deriv h t
    linarith
  have hA1 : HolB 1 (deriv A) := by
    rw [hAd']; exact (HolB.const 1 κ).add ((HolB.const 1 sn).mul hh1)
  have hA2 : HolB lam (deriv (deriv A)) := by
    have : deriv (deriv A) = fun t => sn * deriv (deriv h) t := by
      rw [hAd']; funext t
      exact (((dh' t).hasDerivAt.const_mul sn).const_add κ).deriv
    rw [this]; exact (HolB.const lam sn).mul hh2
  have hgC : C2B lam (fun t => cs * h t) := C2B.mul hlam.1 hlam.2 (C2B.const lam cs) hC
  have hc12 : (0 : ℝ) < 1 / 2 := by norm_num
  set ai := ainv A hAc2 (1 / 2) hc12 hAc with hai
  have hftC : C2B lam (fun y => cs * h (ai y)) :=
    C2B.comp_ainv hlam.1 hlam.2 A hAc2 (1 / 2) hc12 hAc hA1 hA2 hgC
  have hAs0 : A s0 = 0 := by simp [hA, h0]
  have hai0 : ai 0 = s0 := by
    have := ainv_a A hAc2 (1 / 2) hc12 hAc s0; rw [hAs0] at this; exact this
  set ft : ℝ → ℝ := fun y => cs * h (ai y) with hft
  have hft0 : ft 0 = 0 := by simp [hft, hai0, h0]
  have hftd : ∀ y, HasDerivAt ft (cs * deriv h (ai y) * (deriv A (ai y))⁻¹) y := fun y => by
    have := ((dh (ai y)).hasDerivAt.const_mul cs).comp y (hasDerivAt_ainv A hAc2 (1 / 2) hc12 hAc y)
    exact this
  have hftd0 : deriv ft 0 = 0 := by rw [(hftd 0).deriv, hai0, hd0]; ring
  obtain ⟨cft, -, -, ⟨⟨B2, hB2⟩, -⟩⟩ := id hftC
  obtain ⟨dft, cft'⟩ := c2_deriv cft
  have dft' := cft'.differentiable one_ne_zero
  have hB2' : ∀ u, ‖deriv (deriv ft) u‖ ≤ |B2| := fun u => by
    rw [Real.norm_eq_abs]; exact (hB2 u).trans (le_abs_self _)
  have hd1 : ∀ u, |deriv ft u| ≤ |B2| * |u| := fun u => by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv ft) (fun x _ => dft' x)
      (fun x _ => hB2' x) (mem_univ 0) (mem_univ u)
    simpa [hftd0, Real.norm_eq_abs] using this
  have hK : ∀ y, |ft y| ≤ |B2| * y ^ 2 := fun y => by
    have := (convex_uIcc 0 y).norm_image_sub_le_of_norm_deriv_le (f := ft) (fun x _ => dft x)
      (C := |B2| * |y|) (fun u hu => by
        rw [Real.norm_eq_abs]
        refine (hd1 u).trans ?_
        have := abs_sub_left_of_mem_uIcc hu
        simp only [sub_zero] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _))
      left_mem_uIcc right_mem_uIcc
    simp only [hft0, sub_zero, Real.norm_eq_abs] at this
    calc |ft y| ≤ |B2| * |y| * |y| := this
      _ = |B2| * y ^ 2 := by rw [mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)]
  refine ⟨ε, hε, |B2|, ft, rotQ (-sn) cs hcs, abs_nonneg _, hftC, hK, fun x hx => ?_⟩
  -- the key monotonicity argument
  set u := x 0 - s0
  set v := x 1 - f s0
  have hy0 : (rotQ (-sn) cs hcs (x - gpt f s0)) 0 = cs * u + sn * v := by
    simp [rotQ_apply, gpt, pt, u, v]
  have hy1 : (rotQ (-sn) cs hcs (x - gpt f s0)) 1 = -sn * u + cs * v := by
    simp [rotQ_apply, gpt, pt, u, v]
  rw [hy0, hy1]
  set t := ai (cs * u + sn * v)
  have hAt : A t = cs * u + sn * v := a_ainv A hAc2 (1 / 2) hc12 hAc _
  set d := -sn * u + cs * v - cs * h t with hd
  have eqA : κ * (t - s0) + sn * h t = cs * u + sn * v := hAt
  have hu : u = (t - s0) - sn * d := by
    rw [hd]
    linear_combination (-cs) * eqA + (t - s0) * hcsκ - u * hcs
  have hv : v = k * (t - s0) + h t + cs * d := by
    rw [hd]
    linear_combination (-sn) * eqA + (t - s0) * hsnκ + (h t - v) * hcs
  have hfx : f (x 0) = f s0 + k * (x 0 - s0) + h (x 0) := by rw [heq (x 0) hx]; ring
  have hx0 : x 0 = t - sn * d := by linarith
  have hdiff : x 1 - f (x 0) = κ * d + (h t - h (t - sn * d)) := by
    have : x 1 = f s0 + v := by simp [v]
    rw [this, hfx, hv, ← hx0]
    have : x 0 - s0 = u := rfl
    rw [this, hu]
    linear_combination d * hcsk
  have hhd : |h t - h (t - sn * d)| ≤ 1 / 2 * |d| := by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := h) (fun x _ => dh x)
      (C := 1 / 2) (fun x _ => by rw [Real.norm_eq_abs]; exact hdb x) (mem_univ (t - sn * d)) (mem_univ t)
    simp only [Real.norm_eq_abs, show t - (t - sn * d) = sn * d by ring, abs_mul] at this
    calc |h t - h (t - sn * d)| ≤ 1 / 2 * (|sn| * |d|) := this
      _ ≤ 1 / 2 * (1 * |d|) := by gcongr
      _ = 1 / 2 * |d| := by ring
  have hftt : ft (cs * u + sn * v) = cs * h t := rfl
  rw [hftt]
  have hd' : (-sn * u + cs * v < cs * h t) ↔ d < 0 := by rw [hd]; constructor <;> intro h <;> linarith
  rw [hd']
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have := neg_abs_le (h t - h (t - sn * d))
    rw [abs_of_nonneg hge] at hhd
    nlinarith
  · intro hlt
    have := le_abs_self (h t - h (t - sn * d))
    rw [abs_of_neg hlt] at hhd
    nlinarith

set_option maxHeartbeats 1000000 in
theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
    (hf' : IsC2Lambda lam f) (s0 : ℝ) :
    ∃ δ1 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ1 →
      ∃ D0 : Set R2, IsC2LambdaDomain lam D0 ∧
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 ∧ D0 ⊆ Dminus f ∧
        D0 ⊆ Metric.ball (gpt f s0) (3 * δ) := by
  obtain ⟨ε, hε, K, ft, Rot, hK0, hftC, hK, hrot⟩ := rot_graph f hf lam hlam hf' s0
  refine ⟨min (ε / 3) (1 / (100 * (K + 1))), lt_min (by linarith) (by positivity), fun δ hδ hδ1 => ?_⟩
  have hδε : 3 * δ < ε := by have := lt_of_lt_of_le hδ1 (min_le_left _ _); linarith
  have hδK : K * δ ≤ 1 / 100 := by
    have h1 := lt_of_lt_of_le hδ1 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  set ρ : ℝ := 23 * δ / 10 with hρ
  set m : ℝ := -(δ / 2) with hm
  have hρ0 : 0 < ρ := by positivity
  have hsqb : ∀ t, |t - 0| ≤ ρ → 113 * δ / 50 < |t - 0| →
      Real.sqrt (ρ ^ 2 - (t - 0) ^ 2) ≤ 43 * δ / 100 := by
    intro t _ ht2
    have : (113 * δ / 50) ^ 2 < (t - 0) ^ 2 := by
      rw [← sq_abs (t - 0)]; exact pow_lt_pow_left₀ ht2 (by positivity) two_ne_zero
    calc Real.sqrt (ρ ^ 2 - (t - 0) ^ 2) ≤ Real.sqrt ((43 * δ / 100) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hρ]; nlinarith)
      _ = 43 * δ / 100 := Real.sqrt_sq (by positivity)
  have hftlow : ∀ t, |t - 0| ≤ ρ → -(6 * δ / 100) ≤ ft t := by
    intro t ht
    have h1 := hK t
    have h2 : t ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs t]; simp only [sub_zero] at ht; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h3 : K * t ^ 2 ≤ K * ρ ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
    have h4 : K * ρ ^ 2 ≤ 6 * δ / 100 := by
      rw [hρ]; nlinarith
    have := neg_abs_le (ft t)
    linarith
  obtain ⟨T, Tc, TF1, Tf, Tmax, hE⟩ := graph_disc_domain lam hlam ft hftC 0 m ρ
    (113 * δ / 50) (227 * δ / 100) (57 * δ / 25) (229 * δ / 100)
    (by positivity) (by linarith) (by linarith) (by linarith) (by rw [hρ]; linarith)
    (fun t ht1 ht2 => by have := hsqb t ht1 ht2; have := hftlow t ht1; rw [hm]; linarith)
    (fun t ht => by have := hftlow t ht; rw [hm]; linarith)
  set E := {y : R2 | |y 0 - 0| < ρ ∧ m - Real.sqrt (ρ ^ 2 - (y 0 - 0) ^ 2) < y 1 ∧ y 1 < T (y 0)}
    with hEdef
  set x0 := gpt f s0
  have hc0 : ∀ x : R2, |x 0 - s0| ≤ ‖x - x0‖ := fun x => by
    have := abs_coord_le'' (x - x0) 0
    simpa [x0, gpt, pt] using this
  have hnm : ∀ x : R2, ‖Rot (x - x0)‖ = ‖x - x0‖ := fun x => LinearIsometryEquiv.norm_map _ _
  have hEball : ∀ y ∈ E, ‖y‖ < 3 * δ := by
    rintro y ⟨a1, a2, a3⟩
    have hn := norm_sq_R2 y
    have hy0 : y 0 ^ 2 < ρ ^ 2 := by
      rw [← sq_abs]; simp only [sub_zero] at a1; exact pow_lt_pow_left₀ a1 (abs_nonneg _) two_ne_zero
    by_cases hc : y 1 < m + Real.sqrt (ρ ^ 2 - (y 0 - 0) ^ 2)
    · have hb := (ball_iff_sq 0 m ρ hρ0 y).mpr ⟨a1, a2, hc⟩
      rw [Metric.mem_ball, dist_eq_norm] at hb
      have hpm : ‖(pt 0 m : R2)‖ = δ / 2 := by
        have h2 : ‖(pt 0 m : R2)‖ ^ 2 = (δ / 2) ^ 2 := by
          rw [norm_sq_R2]; simp [pt, hm]
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h2
      calc ‖y‖ = ‖(y - pt 0 m) + pt 0 m‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - pt 0 m‖ + ‖(pt 0 m : R2)‖ := norm_add_le _ _
        _ < ρ + δ / 2 := by rw [hpm]; linarith
        _ ≤ 3 * δ := by rw [hρ]; linarith
    · push_neg at hc
      have hs := Real.sqrt_nonneg (ρ ^ 2 - (y 0 - 0) ^ 2)
      have hT : T (y 0) ≤ ft (y 0) := by
        rcases Tmax (y 0) with h | h
        · exact h
        · exfalso; linarith
      have h1 := hK (y 0)
      have h2 : K * y 0 ^ 2 ≤ K * ρ ^ 2 := mul_le_mul_of_nonneg_left hy0.le hK0
      have h3 : K * ρ ^ 2 ≤ 6 * δ / 100 := by rw [hρ]; nlinarith
      have h4 := le_abs_self (ft (y 0))
      have hy1a : y 1 ≤ 6 * δ / 100 := by linarith
      have hy1b : -(δ / 2) ≤ y 1 := by rw [hm] at hc; linarith
      have : ‖y‖ ^ 2 < (3 * δ) ^ 2 := by rw [hn, hρ] at *; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  refine ⟨{x : R2 | Rot (x - x0) ∈ E}, isC2LambdaDomain_preimage lam E hE Rot x0, ?_, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx1
    have hx2' : x 1 < f (x 0) := hx2
    set y := Rot (x - x0)
    have hyn : ‖y‖ < 2 * δ := by rw [hnm]; exact hx1
    have hlt := (hrot x (by linarith [hc0 x])).mp hx2'
    have hy0 : |y 0| < 2 * δ := (abs_coord_le'' y 0).trans_lt hyn
    show y ∈ E
    refine ⟨by simp only [sub_zero]; rw [hρ]; linarith, ?_, ?_⟩
    · by_contra hcon
      push_neg at hcon
      have hs := Real.sqrt_nonneg (ρ ^ 2 - (y 0 - 0) ^ 2)
      have hsq : Real.sqrt (ρ ^ 2 - (y 0 - 0) ^ 2) ^ 2 = ρ ^ 2 - y 0 ^ 2 := by
        rw [Real.sq_sqrt]
        · ring
        · have : (y 0 - 0) ^ 2 ≤ ρ ^ 2 := by
            rw [← sq_abs]; simp only [sub_zero]
            exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hρ]; linarith) 2
          linarith
      have hn := norm_sq_R2 y
      have : ‖y‖ ^ 2 < (2 * δ) ^ 2 := pow_lt_pow_left₀ hyn (norm_nonneg _) two_ne_zero
      have hy1 : Real.sqrt (ρ ^ 2 - (y 0 - 0) ^ 2) ≤ -y 1 := by rw [hm] at hcon; linarith
      have : ρ ^ 2 - y 0 ^ 2 ≤ y 1 ^ 2 := by rw [← hsq]; nlinarith
      rw [hρ] at this; nlinarith
    · rw [TF1 (y 0) (by simp only [sub_zero]; linarith)]; exact hlt
  · intro x hx
    have hy := hEball _ hx
    rw [hnm] at hy
    have := (hrot x (by linarith [hc0 x])).mpr (lt_of_lt_of_le hx.2.2 (Tf _ hx.1.le))
    exact this
  · intro x hx
    have hy := hEball _ hx
    rw [hnm] at hy
    rw [Metric.mem_ball, dist_eq_norm]; exact hy
