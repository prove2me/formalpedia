-- Prove2me | solution 1 for AtlasLightBending.half_model_comparison
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-11-29T17:14:49.38612+00:00
-- url     : https://prove2.me/submissions/4a67d45f-acfd-47b7-8941-18c3344cebe4

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc

section
open Filter Topology
open scoped ContDiff

namespace ExactVacuumAtlas

variable {n : ℕ}

theorem pd_eq_of_hasDerivAt {f : Pt n → ℝ} {x : Pt n} {i : Fin n} {d : ℝ}
    (h : HasDerivAt (fun u : ℝ => f (Function.update x i u)) d (x i)) : pd i f x = d :=
  h.deriv

theorem pd_const (c : ℝ) (i : Fin n) (x : Pt n) : pd i (fun _ => c) x = 0 := by
  simp [pd]

/-- Near `u = xᵢ`, the slice `u ↦ x with xᵢ := u` stays inside an open set containing `x`. -/
theorem eventually_update_mem {V : Set (Pt n)} (hV : IsOpen V) {x : Pt n} (hx : x ∈ V)
    (i : Fin n) : ∀ᶠ u in 𝓝 (x i), Function.update x i u ∈ V := by
  have hc : Continuous fun u : ℝ => Function.update x i u :=
    continuous_const.update i continuous_id
  have hmem : V ∈ 𝓝 (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hV.mem_nhds hx
  exact hc.continuousAt.preimage_mem_nhds hmem

/-- `pd` is local: functions that agree on an open set have the same `pd` there. -/
theorem pd_congr_of_eqOn {f h : Pt n → ℝ} {V : Set (Pt n)} (hV : IsOpen V) {x : Pt n}
    (hx : x ∈ V) (hfh : Set.EqOn f h V) (i : Fin n) : pd i f x = pd i h x := by
  unfold pd
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_update_mem hV hx i] with u hu
  exact hfh hu

end ExactVacuumAtlas
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Squared spatial radius. -/
def rsq (x : Pt 4) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

theorem rad_eq (x : Pt 4) : rad x = Real.sqrt (rsq x) := rfl

theorem rsq_nonneg (x : Pt 4) : 0 ≤ rsq x := by unfold rsq; positivity

theorem rad_sq (x : Pt 4) : rad x ^ 2 = rsq x := Real.sq_sqrt (rsq_nonneg x)

theorem contDiff_rsq : ContDiff ℝ ∞ rsq := by
  unfold rsq
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Pt 4 => x i := fun i => by simpa using contDiff_pi.mp contDiff_id i
  exact (((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)

theorem continuous_rad : Continuous rad := by
  have : rad = fun x => Real.sqrt (rsq x) := rfl
  rw [this]; exact contDiff_rsq.continuous.sqrt

theorem isOpen_Omega : IsOpen Omega := isOpen_lt continuous_const continuous_rad

/-- Diagonal coefficient of `h`: `2` on `00`, `2γ` on `ii`, `0` off the diagonal. -/
def hd (γ : ℝ) (i j : Fin 4) : ℝ := if i = j then (if i = 0 then 2 else 2 * γ) else 0

theorem hPert_eq (m γ : ℝ) (i j : Fin 4) : hPert m γ i j = fun x => hd γ i j * pot m x := by
  funext x; unfold hPert hd; split_ifs <;> ring

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Targets

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Main result: `m > 0`, `b > 0`, any first-order ray and the first-order vacuum condition give `γ = 1` and
`D_ξ(L) → 4m/b`. -/
def GrBending : Prop :=
  ∀ m γ b : ℝ, 0 < m → 0 < b → ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ → LinearVacuum m γ →
    γ = 1 ∧ Tendsto (deflD ξ) atTop (𝓝 (4 * m / b))

/-- Comparison model `γ = 0` (time-component-only perturbation): `D_ξ(L) → 2m/b`, it violates the first-order vacuum
condition, it has complete rays, and under the vacuum hypotheses the half value is excluded. -/
def HalfModelComparison : Prop :=
  ∀ m b : ℝ, 0 < m → 0 < b →
    (∀ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ → Tendsto (deflD ξ) atTop (𝓝 (2 * m / b))) ∧
    ¬ LinearVacuum m 0 ∧
    (∃ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ) ∧
    (∀ γ : ℝ, ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ → LinearVacuum m γ →
      ¬ Tendsto (deflD ξ) atTop (𝓝 (2 * m / b)))

end AtlasLightBending.Targets
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem pd_etaM (c k b : Fin 4) (y : Pt 4) : pd c (etaM k b) y = 0 := pd_const _ c y

/-- `Γ[η] = 0` everywhere. -/
theorem christoffel_etaM (a b c : Fin 4) (y : Pt 4) : christoffel etaM etaM a b c y = 0 := by
  simp [christoffel, pd_etaM]

theorem chr1_eq (m γ : ℝ) (a b c : Fin 4) (x : Pt 4) :
    chr1 m γ a b c x = (∑ k : Fin 4, eta 3 a k *
      (pd c (hPert m γ k b) x + pd b (hPert m γ k c) x - pd k (hPert m γ b c) x)) / 2 := by
  simp [chr1, chrVar, pd_etaM, etaM]

theorem ric1_eq (m γ : ℝ) (μ ν : Fin 4) (x : Pt 4) :
    ric1 m γ μ ν x = ∑ i : Fin 4, (pd i (chr1 m γ i μ ν) x - pd ν (chr1 m γ i μ i) x) := by
  have h0 : christoffel etaM etaM = fun _ _ _ _ => (0 : ℝ) := by
    funext a b c y; exact christoffel_etaM a b c y
  simp only [ric1, ricciVar, ricciLin, h0, chr1, mul_zero, zero_mul, add_zero, sub_zero,
    Finset.sum_const_zero]

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Spatial coordinate `x^k` (`0` for the time index). -/
def sp (k : Fin 4) (x : Pt 4) : ℝ := if k = 0 then 0 else x k

/-- Spatial Kronecker delta (`0` if either index is the time index). -/
def dl (i k : Fin 4) : ℝ := if k = 0 then 0 else if k = i then 1 else 0

/-- Explicit gradient `∂_k U = -m x^k / r³` (`0` for `k = 0`). -/
noncomputable def gU (m : ℝ) (k : Fin 4) (x : Pt 4) : ℝ := -m * sp k x / rad x ^ 3

/-- Explicit Hessian `∂_i ∂_k U = m (3 x^i x^k / r⁵ - δ_ik / r³)` (`0` if an index is `0`). -/
noncomputable def hU (m : ℝ) (i k : Fin 4) (x : Pt 4) : ℝ :=
  m * (3 * sp i x * sp k x / rad x ^ 5 - dl i k / rad x ^ 3)

theorem rsq_eq_sp (x : Pt 4) : rsq x = sp 1 x ^ 2 + sp 2 x ^ 2 + sp 3 x ^ 2 := by
  simp [rsq, sp]

theorem hasDerivAt_upd (x : Pt 4) (i j : Fin 4) :
    HasDerivAt (fun u => Function.update x i u j) (if j = i then 1 else 0) (x i) := by
  have h := hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j
  simpa [Pi.single_apply] using h

theorem hasDerivAt_sp_slice (x : Pt 4) (i k : Fin 4) :
    HasDerivAt (fun u => sp k (Function.update x i u)) (dl i k) (x i) := by
  by_cases hk : k = 0
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_const _ _
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_upd x i k

theorem hasDerivAt_rsq_slice (x : Pt 4) (i : Fin 4) :
    HasDerivAt (fun u => rsq (Function.update x i u)) (2 * sp i x) (x i) := by
  have h := (((hasDerivAt_sp_slice x i 1).pow 2).add ((hasDerivAt_sp_slice x i 2).pow 2)).add
    ((hasDerivAt_sp_slice x i 3).pow 2)
  simp only [Function.update_eq_self] at h
  have e : (fun u => rsq (Function.update x i u)) =
      fun u => sp 1 (Function.update x i u) ^ 2 + sp 2 (Function.update x i u) ^ 2 +
        sp 3 (Function.update x i u) ^ 2 := by
    funext u; exact rsq_eq_sp _
  rw [e]
  apply h.congr_deriv
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp +decide [sp, dl]

theorem rsq_ne {x : Pt 4} (hx : x ∈ Omega) : rsq x ≠ 0 := by
  intro h0; have h1 : 0 < rad x := hx
  rw [rad_eq, h0, Real.sqrt_zero] at h1; exact lt_irrefl _ h1

theorem hasDerivAt_rad_slice {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => rad (Function.update x i u)) (sp i x / rad x) (x i) := by
  have h := (hasDerivAt_rsq_slice x i).sqrt (by rw [Function.update_eq_self]; exact rsq_ne hx)
  rw [Function.update_eq_self] at h
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h' : HasDerivAt (fun u => rad (Function.update x i u)) (2 * sp i x / (2 * rad x)) (x i) := h
  refine h'.congr_deriv ?_
  field_simp

theorem hasDerivAt_pot_slice (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => pot m (Function.update x i u)) (gU m i x) (x i) := by
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h := (hasDerivAt_const (x i) m).div (hasDerivAt_rad_slice hx i)
    (by simp only [Function.update_eq_self]; exact hr)
  simp only [Function.update_eq_self] at h
  have h' : HasDerivAt (fun u => pot m (Function.update x i u))
      ((0 * rad x - m * (sp i x / rad x)) / rad x ^ 2) (x i) := h
  refine h'.congr_deriv ?_
  unfold gU; field_simp; ring

theorem hasDerivAt_gU_slice (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i k : Fin 4) :
    HasDerivAt (fun u => gU m k (Function.update x i u)) (hU m i k x) (x i) := by
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h := ((hasDerivAt_sp_slice x i k).const_mul (-m)).div ((hasDerivAt_rad_slice hx i).pow 3)
    (by simp only [Pi.pow_apply, Function.update_eq_self]; exact pow_ne_zero 3 hr)
  simp only [Pi.pow_apply, Function.update_eq_self] at h
  have h' : HasDerivAt (fun u => gU m k (Function.update x i u))
      ((-m * dl i k * rad x ^ 3 - -m * sp k x * (↑3 * rad x ^ (3 - 1) * (sp i x / rad x))) /
        (rad x ^ 3) ^ 2) (x i) := h
  refine h'.congr_deriv ?_
  unfold hU; field_simp; ring

theorem pd_pot (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (k : Fin 4) : pd k (pot m) x = gU m k x :=
  pd_eq_of_hasDerivAt (hasDerivAt_pot_slice m hx k)

theorem pd_hPert (m γ : ℝ) (c k b : Fin 4) (y : Pt 4) :
    pd c (hPert m γ k b) y = hd γ k b * pd c (pot m) y := by
  rw [hPert_eq]; unfold pd; exact deriv_const_mul_field _

/-- `etaD a = η_aa`. -/
def etaD (a : Fin 4) : ℝ := if a = 0 then -1 else 1

theorem sum_eta (a : Fin 4) (F : Fin 4 → ℝ) : ∑ k : Fin 4, eta 3 a k * F k = etaD a * F a := by
  simp [eta, Matrix.diagonal_apply, etaD]

/-- Explicit `Γ⁽¹⁾` on `Ω`. -/
noncomputable def C1 (m γ : ℝ) (a b c : Fin 4) (y : Pt 4) : ℝ :=
  etaD a * (hd γ a b * gU m c y + hd γ a c * gU m b y - hd γ b c * gU m a y) / 2

/-- Its slice derivative along `xⁱ`. -/
noncomputable def C1d (m γ : ℝ) (i a b c : Fin 4) (x : Pt 4) : ℝ :=
  etaD a * (hd γ a b * hU m i c x + hd γ a c * hU m i b x - hd γ b c * hU m i a x) / 2

theorem chr1_omega (m γ : ℝ) {y : Pt 4} (hy : y ∈ Omega) (a b c : Fin 4) :
    chr1 m γ a b c y = C1 m γ a b c y := by
  rw [chr1_eq]
  simp only [pd_hPert, pd_pot m hy]
  rw [sum_eta a (fun k => hd γ k b * gU m c y + hd γ k c * gU m b y - hd γ b c * gU m k y)]
  rfl

theorem hasDerivAt_C1_slice (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i a b c : Fin 4) :
    HasDerivAt (fun u => C1 m γ a b c (Function.update x i u)) (C1d m γ i a b c x) (x i) := by
  have h := (((((hasDerivAt_gU_slice m hx i c).const_mul (hd γ a b)).add
    ((hasDerivAt_gU_slice m hx i b).const_mul (hd γ a c))).sub
    ((hasDerivAt_gU_slice m hx i a).const_mul (hd γ b c))).const_mul (etaD a)).div_const 2
  exact h

theorem pd_chr1 (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i a b c : Fin 4) :
    pd i (chr1 m γ a b c) x = C1d m γ i a b c x := by
  rw [pd_congr_of_eqOn isOpen_Omega hx (fun y hy => chr1_omega m γ hy a b c) i]
  exact pd_eq_of_hasDerivAt (hasDerivAt_C1_slice m γ hx i a b c)

theorem ric1_omega (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (μ ν : Fin 4) :
    ric1 m γ μ ν x = ∑ i : Fin 4, (C1d m γ i i μ ν x - C1d m γ ν i μ i x) := by
  rw [ric1_eq]; simp only [pd_chr1 m γ hx]

/-- Laplacian of the explicit Hessian vanishes on `Ω`. -/
theorem lap_hU (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) : hU m 1 1 x + hU m 2 2 x + hU m 3 3 x = 0 := by
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = rad x ^ 2 := (rad_sq x).symm
  have e : hU m 1 1 x + hU m 2 2 x + hU m 3 3 x =
      m * (3 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / rad x ^ 5 - 3 / rad x ^ 3) := by
    simp +decide [hU, sp, dl] <;> ring
  rw [e, h2]; field_simp; ring

theorem ric1_spatial (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    ric1 m γ i j x = (1 - γ) * hU m j i x -
      γ * (if i = j then 1 else 0) * (hU m 1 1 x + hU m 2 2 x + hU m 3 3 x) := by
  rw [ric1_omega m γ hx]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; exact hi rfl)
    | (exfalso; exact hj rfl)
    | (simp +decide only [Fin.sum_univ_four, C1d, etaD, hd, hU, sp, dl, Fin.isValue, ↓reduceIte]
       norm_num; ring)

theorem mem_Omega_axis {t a : ℝ} (ha : 0 < a) : (![t, a, 0, 0] : Pt 4) ∈ Omega := by
  have : rad ![t, a, 0, 0] = a := by
    simp [rad, Real.sqrt_sq ha.le]
  show 0 < rad _; rw [this]; exact ha

theorem rad_axis {t a : ℝ} (ha : 0 < a) : rad ![t, a, 0, 0] = a := by
  simp [rad, Real.sqrt_sq ha.le]

theorem ric1_axis (m γ t a : ℝ) (ha : 0 < a) : ric1 m γ 1 1 ![t, a, 0, 0] = 2 * (1 - γ) * m / a ^ 3 := by
  have hx := mem_Omega_axis (t := t) ha
  rw [ric1_spatial m γ hx 1 1 one_ne_zero one_ne_zero, lap_hU m hx]
  simp only [hU, sp, dl, rad_axis ha, Fin.isValue]
  norm_num
  field_simp
  ring

theorem gamma_one_of_linearVacuum {m γ : ℝ} (hm : m ≠ 0) (hv : LinearVacuum m γ) : γ = 1 := by
  have h := hv _ (mem_Omega_axis (t := 0) one_pos) 1 1
  rw [ric1_axis m γ 0 1 one_pos] at h
  have h2 : (1 - γ) * m = 0 := by linarith [h]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hm

theorem not_linearVacuum_zero {m : ℝ} (hm : 0 < m) : ¬ LinearVacuum m 0 := by
  intro hv; have := gamma_one_of_linearVacuum hm.ne' hv; norm_num at this

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem rad_q0 (b s : ℝ) : rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) := by
  simp [rad, q0]

theorem q0_mem {b : ℝ} (hb : 0 < b) (s : ℝ) : q0 b s ∈ Omega := by
  show 0 < rad (q0 b s); rw [rad_q0]; exact Real.sqrt_pos.mpr (by positivity)

theorem differentiable_vel {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (μ : Fin 4) :
    Differentiable ℝ fun t => vel ξ t μ := by
  have h : ContDiff ℝ (1 + 1) fun t => ξ t μ := by
    rw [one_add_one_eq_two]; exact contDiff_pi.1 hξ μ
  exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable one_ne_zero

theorem gU_q0 (m b s : ℝ) (k : Fin 4) :
    gU m k (q0 b s) = -m * sp k (q0 b s) / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  rw [gU, rad_q0]

theorem contraction (m γ : ℝ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  simp only [chr1_omega m γ (q0_mem hb s), C1, gU_q0]
  simp +decide only [Fin.sum_univ_four, etaD, hd, sp, q0, kVec, Fin.isValue, ↓reduceIte]
  simp only [show (![s, b, 0, s] : Pt 4) 0 = s by rfl,
    show (![s, b, 0, s] : Pt 4) 1 = b by rfl,
    show (![s, b, 0, s] : Pt 4) 2 = 0 by rfl,
    show (![s, b, 0, s] : Pt 4) 3 = s by rfl,
    show (![1, 0, 0, 1] : Pt 4) 0 = 1 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 1 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 2 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 3 = 1 by rfl] 
  norm_num <;> repeat' apply And.intro
  all_goals ring

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

section rho

variable {b : ℝ} (hb : 0 < b)
include hb

theorem rho_pos (s : ℝ) : 0 < Real.sqrt (b ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem rho_sq (s : ℝ) : Real.sqrt (b ^ 2 + s ^ 2) ^ 2 = b ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)

theorem lt_rho (s : ℝ) : s < Real.sqrt (b ^ 2 + s ^ 2) ∧ -s < Real.sqrt (b ^ 2 + s ^ 2) := by
  have h1 := rho_pos hb s
  have h2 := rho_sq hb s
  constructor <;> nlinarith [sq_nonneg (s - Real.sqrt (b ^ 2 + s ^ 2)),
    sq_nonneg (s + Real.sqrt (b ^ 2 + s ^ 2)), mul_pos hb hb]

theorem hasDerivAt_rho (s : ℝ) :
    HasDerivAt (fun t => Real.sqrt (b ^ 2 + t ^ 2)) (s / Real.sqrt (b ^ 2 + s ^ 2)) s := by
  have h := ((hasDerivAt_pow 2 s).const_add (b ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := rho_pos hb s
  field_simp; ring

theorem hasDerivAt_arsinh_div (s : ℝ) :
    HasDerivAt (fun t => Real.arsinh (t / b)) (1 / Real.sqrt (b ^ 2 + s ^ 2)) s := by
  have h := (Real.hasDerivAt_arsinh (s / b)).comp s ((hasDerivAt_id' s).div_const b)
  refine h.congr_deriv ?_
  have hρ : Real.sqrt (b ^ 2 + s ^ 2) = b * Real.sqrt (1 + (s / b) ^ 2) := by
    rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    congr 1; field_simp
  rw [hρ]
  have := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + (s / b) ^ 2 by positivity)
  field_simp

theorem hasDerivAt_inv_rho (s : ℝ) :
    HasDerivAt (fun t => 1 / Real.sqrt (b ^ 2 + t ^ 2)) (-s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_rho hb s) (rho_pos hb s).ne'
  have h' : HasDerivAt (fun t => 1 / Real.sqrt (b ^ 2 + t ^ 2))
      ((0 * Real.sqrt (b ^ 2 + s ^ 2) - 1 * (s / Real.sqrt (b ^ 2 + s ^ 2))) /
        Real.sqrt (b ^ 2 + s ^ 2) ^ 2) s := h
  refine h'.congr_deriv ?_
  have := rho_pos hb s
  field_simp; ring

theorem hasDerivAt_s_div_rho (s : ℝ) :
    HasDerivAt (fun t => t / Real.sqrt (b ^ 2 + t ^ 2)) (b ^ 2 / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s := by
  have h := (hasDerivAt_id' s).div (hasDerivAt_rho hb s) (rho_pos hb s).ne'
  have h' : HasDerivAt (fun t => t / Real.sqrt (b ^ 2 + t ^ 2))
      ((1 * Real.sqrt (b ^ 2 + s ^ 2) - s * (s / Real.sqrt (b ^ 2 + s ^ 2))) /
        Real.sqrt (b ^ 2 + s ^ 2) ^ 2) s := h
  refine h'.congr_deriv ?_
  have h0 := rho_pos hb s
  have h2 := rho_sq hb s
  have hnum : 1 * Real.sqrt (b ^ 2 + s ^ 2) - s * (s / Real.sqrt (b ^ 2 + s ^ 2)) =
      b ^ 2 / Real.sqrt (b ^ 2 + s ^ 2) := by
    field_simp; nlinarith [h2]
  rw [hnum]; field_simp

end rho

section witness

variable (m γ : ℝ) {b : ℝ} (hb : 0 < b)
include hb

theorem hasDerivAt_W0 (s : ℝ) :
    HasDerivAt (fun t => rayWitness m γ b t 0) (2 * m * (1 / Real.sqrt (b ^ 2 + s ^ 2))) s :=
  (hasDerivAt_arsinh_div hb s).const_mul (2 * m)

theorem hasDerivAt_W1 (s : ℝ) :
    HasDerivAt (fun t => rayWitness m γ b t 1)
      (-((1 + γ) * m / b) * (1 + s / Real.sqrt (b ^ 2 + s ^ 2))) s :=
  ((hasDerivAt_id' s).add (hasDerivAt_rho hb s)).const_mul (-((1 + γ) * m / b))

omit hb in
theorem hasDerivAt_W2 (s : ℝ) : HasDerivAt (fun t => rayWitness m γ b t 2) 0 s :=
  hasDerivAt_const s (0 : ℝ)

theorem hasDerivAt_W3 (s : ℝ) :
    HasDerivAt (fun t => rayWitness m γ b t 3) ((1 - γ) * m * (1 / Real.sqrt (b ^ 2 + s ^ 2))) s :=
  (hasDerivAt_arsinh_div hb s).const_mul ((1 - γ) * m)

theorem vel_W (s : ℝ) :
    vel (rayWitness m γ b) s 0 = 2 * m * (1 / Real.sqrt (b ^ 2 + s ^ 2)) ∧
    vel (rayWitness m γ b) s 1 = -((1 + γ) * m / b) * (1 + s / Real.sqrt (b ^ 2 + s ^ 2)) ∧
    vel (rayWitness m γ b) s 2 = 0 ∧
    vel (rayWitness m γ b) s 3 = (1 - γ) * m * (1 / Real.sqrt (b ^ 2 + s ^ 2)) :=
  ⟨(hasDerivAt_W0 m γ hb s).deriv, (hasDerivAt_W1 m γ hb s).deriv, (hasDerivAt_W2 m γ (b := b) s).deriv,
    (hasDerivAt_W3 m γ hb s).deriv⟩

theorem acc_W (s : ℝ) :
    acc (rayWitness m γ b) s 0 = -(2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
    acc (rayWitness m γ b) s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
    acc (rayWitness m γ b) s 2 = 0 ∧
    acc (rayWitness m γ b) s 3 = -((1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) := by
  have e : ∀ μ : Fin 4, (fun t => vel (rayWitness m γ b) t μ) =
      fun t => [2 * m * (1 / Real.sqrt (b ^ 2 + t ^ 2)),
        -((1 + γ) * m / b) * (1 + t / Real.sqrt (b ^ 2 + t ^ 2)), 0,
        (1 - γ) * m * (1 / Real.sqrt (b ^ 2 + t ^ 2))].getD μ 0 := by
    intro μ; funext t; fin_cases μ <;> simp [vel_W m γ hb t]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold acc
  · rw [e 0]
    refine ((hasDerivAt_inv_rho hb s).const_mul (2 * m)).deriv.trans ?_
    ring
  · rw [e 1]
    refine (((hasDerivAt_s_div_rho hb s).const_add 1).const_mul (-((1 + γ) * m / b))).deriv.trans ?_
    have := rho_pos hb s
    field_simp
  · rw [e 2]; simp
  · rw [e 3]
    refine ((hasDerivAt_inv_rho hb s).const_mul ((1 - γ) * m)).deriv.trans ?_
    ring

theorem contDiff_W : ContDiff ℝ 2 (rayWitness m γ b) := by
  have hA : ContDiff ℝ 2 fun t : ℝ => Real.arsinh (t / b) :=
    Real.contDiff_arsinh.comp (contDiff_id.div_const b)
  have hρ : ContDiff ℝ 2 fun t : ℝ => Real.sqrt (b ^ 2 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by simp only [id]; positivity
  refine contDiff_pi.2 fun μ => ?_
  fin_cases μ
  · exact contDiff_const.mul hA
  · exact contDiff_const.mul (contDiff_id.add hρ)
  · exact contDiff_const
  · exact contDiff_const.mul hA

theorem firstOrderRay_W : FirstOrderRay m γ b (rayWitness m γ b) := by
  refine ⟨contDiff_W m γ hb, fun s μ => ?_, fun s => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := contraction m γ hb s
    obtain ⟨a0, a1, a2, a3⟩ := acc_W m γ hb s
    fin_cases μ
    all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue])
    · rw [a0, c0]; ring
    · rw [a1, c1]; ring
    · show acc (rayWitness m γ b) s 2 +
        ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0
      rw [a2, c2]; ring
    · show acc (rayWitness m γ b) s 3 +
        ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β = 0
      rw [a3, c3]; ring
  · obtain ⟨v0, v1, v2, v3⟩ := vel_W m γ hb s
    have hρ := rho_pos hb s
    simp +decide only [Fin.sum_univ_four, hPert, pot, rad_q0, eta, Matrix.diagonal_apply, kVec, v0, v1, v2, v3,
      Fin.isValue, ↓reduceIte, show (![1, 0, 0, 1] : Pt 4) 0 = 1 by rfl, show (![1, 0, 0, 1] : Pt 4) 1 = 0 by rfl, show (![1, 0, 0, 1] : Pt 4) 2 = 0 by rfl, show (![1, 0, 0, 1] : Pt 4) 3 = 1 by rfl]
    norm_num
    field_simp
    ring

end witness

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

section calculus

variable {b : ℝ} (hb : 0 < b)
include hb

theorem hasDerivAt_Fb (s : ℝ) :
    HasDerivAt (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s := by
  have e : (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) = fun t => t / Real.sqrt (b ^ 2 + t ^ 2) / b := by
    funext t; rw [div_div, mul_comm]
  rw [e]
  refine ((hasDerivAt_s_div_rho hb s).div_const b).congr_deriv ?_
  field_simp

theorem continuous_kernel : Continuous fun s : ℝ => b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 :=
  continuous_const.div ((continuous_const.add (continuous_pow 2)).sqrt.pow 3)
    fun s => pow_ne_zero 3 (rho_pos hb s).ne'

theorem integral_kernel (L : ℝ) :
    ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 = 2 * L / (b * Real.sqrt (b ^ 2 + L ^ 2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Fb hb x)
    ((continuous_kernel hb).intervalIntegrable _ _)]
  rw [neg_sq]
  have := rho_pos hb L
  field_simp; ring

theorem transverse {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (s : ℝ) :
    acc ξ s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) := by
  have h := hξ.2.1 s 1
  rw [(contraction m γ hb s).2.1] at h
  linarith

theorem deflD_integral {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (L : ℝ) :
    deflD ξ L = (1 + γ) * m * ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  have hacc : (fun s => acc ξ s 1) = fun s => -((1 + γ) * m) * (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) := by
    funext s; rw [transverse hb hξ s]; ring
  have hint : IntervalIntegrable (fun s => acc ξ s 1) MeasureTheory.volume (-L) L := by
    rw [hacc]; exact ((continuous_kernel hb).const_mul _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => vel ξ t 1)
    (f' := fun s => acc ξ s 1)
    (fun x _ => (differentiable_vel hξ.1 1 x).hasDerivAt) hint
  rw [hacc, intervalIntegral.integral_const_mul] at hftc
  unfold deflD
  linarith

theorem deflD_closed {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (L : ℝ) :
    deflD ξ L = 2 * ((1 + γ) * m) * L / (b * Real.sqrt (b ^ 2 + L ^ 2)) := by
  rw [deflD_integral hb hξ, integral_kernel hb]; ring

theorem tail_bound {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) {L : ℝ} (hL : 0 < L) :
    |2 * ((1 + γ) * m) / b - deflD ξ L| ≤ |(1 + γ) * m| * b / L ^ 2 := by
  have hρ : 0 < Real.sqrt (b ^ 2 + L ^ 2) := rho_pos hb L
  have hρL : L < Real.sqrt (b ^ 2 + L ^ 2) := (lt_rho hb L).1
  have h2 : Real.sqrt (b ^ 2 + L ^ 2) ^ 2 = b ^ 2 + L ^ 2 := rho_sq hb L
  rw [deflD_closed hb hξ]
  generalize hκ : (1 + γ) * m = κ
  generalize hρdef : Real.sqrt (b ^ 2 + L ^ 2) = ρ at hρ hρL h2 ⊢
  have hsub : ρ - L = b ^ 2 / (ρ + L) := by
    rw [eq_div_iff (by positivity)]; linear_combination h2
  have key : 2 * κ / b - 2 * κ * L / (b * ρ) = 2 * κ * b / (ρ * (ρ + L)) := by
    have e1 : 2 * κ / b - 2 * κ * L / (b * ρ) = 2 * κ * (ρ - L) / (b * ρ) := by
      field_simp
    rw [e1, hsub]; field_simp
  rw [key, abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (by positivity : 0 < ρ * (ρ + L)),
    abs_two]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk := abs_nonneg κ
  have hprod : 2 * L ^ 2 ≤ ρ * (ρ + L) := by nlinarith
  calc 2 * |κ| * b * L ^ 2 = |κ| * b * (2 * L ^ 2) := by ring
    _ ≤ |κ| * b * (ρ * (ρ + L)) := mul_le_mul_of_nonneg_left hprod (by positivity)

theorem tendsto_deflD {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) :
    Tendsto (deflD ξ) atTop (𝓝 (2 * (1 + γ) * m / b)) := by
  have hbound : Tendsto (fun L : ℝ => |(1 + γ) * m| * b / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h0 : Tendsto (fun L => |deflD ξ L - 2 * (1 + γ) * m / b|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun L => abs_nonneg _) ?_ hbound
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [abs_sub_comm, show 2 * (1 + γ) * m / b = 2 * ((1 + γ) * m) / b by ring]
    exact tail_bound hb hξ hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using h0

end calculus

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem gr_bending : AtlasLightBending.Targets.GrBending := by
  intro m γ b hm hb ξ hξ hv
  have hγ := gamma_one_of_linearVacuum hm.ne' hv
  refine ⟨hγ, ?_⟩
  subst hγ
  have h := tendsto_deflD hb hξ
  rwa [show 2 * (1 + 1) * m / b = 4 * m / b by ring] at h

end AtlasLightBending.Proofs
end

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending
open AtlasLightBending.Proofs

theorem solution :
  ∀ m b : ℝ, 0 < m → 0 < b →
    (∀ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ → Tendsto (deflD ξ) atTop (𝓝 (2 * m / b))) ∧
    ¬ LinearVacuum m 0 ∧
    (∃ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ) ∧
    (∀ γ : ℝ, ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ → LinearVacuum m γ →
      ¬ Tendsto (deflD ξ) atTop (𝓝 (2 * m / b))) := by
  intro m b hm hb
  refine ⟨fun ξ hξ => ?_, not_linearVacuum_zero hm, ⟨_, firstOrderRay_W m 0 hb⟩,
    fun γ ξ hξ hv hT => ?_⟩
  · have h := tendsto_deflD hb hξ
    rwa [show 2 * (1 + 0) * m / b = 2 * m / b by ring] at h
  · have h4 := (gr_bending m γ b hm hb ξ hξ hv).2
    have heq := tendsto_nhds_unique h4 hT
    rw [div_left_inj' hb.ne'] at heq
    linarith
