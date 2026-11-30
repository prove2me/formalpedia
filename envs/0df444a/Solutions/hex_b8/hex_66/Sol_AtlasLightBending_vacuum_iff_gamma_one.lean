-- Prove2me | solution 1 for AtlasLightBending.vacuum_iff_gamma_one
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-11-29T17:15:24.307702+00:00
-- url     : https://prove2.me/submissions/68344396-e5e6-4fee-8a2d-1aefd68ccb65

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

/-- Radial potential derivatives, first-order Ricci components, the axis value, and
`m ≠ 0 → (LinearVacuum m γ ↔ γ = 1)` (with `m = 0 → LinearVacuum m γ` showing `m ≠ 0` is needed). -/
def VacuumIffGammaOne : Prop :=
  ∀ m γ : ℝ,
    (∀ x ∈ Omega, pd 0 (pot m) x = 0 ∧ ∀ i : Fin 4, i ≠ 0 → pd i (pot m) x = -m * x i / rad x ^ 3) ∧
    (∀ x ∈ Omega, ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pd j (pd i (pot m)) x = m * (3 * x i * x j / rad x ^ 5 - (if i = j then 1 else 0) / rad x ^ 3)) ∧
    (∀ x ∈ Omega, pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x = 0) ∧
    (∀ x ∈ Omega,
      ric1 m γ 0 0 x = -(pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x) ∧
      (∀ i : Fin 4, i ≠ 0 → ric1 m γ 0 i x = 0 ∧ ric1 m γ i 0 x = 0) ∧
      (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        ric1 m γ i j x = (1 - γ) * pd j (pd i (pot m)) x - γ * (if i = j then 1 else 0) *
          (pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x))) ∧
    (∀ t a : ℝ, 0 < a → ric1 m γ 1 1 ![t, a, 0, 0] = 2 * (1 - γ) * m / a ^ 3) ∧
    (m = 0 → LinearVacuum m γ) ∧
    (m ≠ 0 → (LinearVacuum m γ ↔ γ = 1))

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

theorem pd_gU (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i k : Fin 4) : pd i (gU m k) x = hU m i k x :=
  pd_eq_of_hasDerivAt (hasDerivAt_gU_slice m hx i k)

theorem pd_pd_pot (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i k : Fin 4) :
    pd i (pd k (pot m)) x = hU m i k x := by
  rw [pd_congr_of_eqOn isOpen_Omega hx (fun y hy => pd_pot m hy k) i]
  exact pd_gU m hx i k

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

theorem ric1_00 (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) :
    ric1 m γ 0 0 x = -(hU m 1 1 x + hU m 2 2 x + hU m 3 3 x) := by
  rw [ric1_omega m γ hx]
  simp +decide only [Fin.sum_univ_four, C1d, etaD, hd, hU, sp, dl, Fin.isValue, ↓reduceIte]
  norm_num; ring

theorem ric1_0i (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) (hi : i ≠ 0) :
    ric1 m γ 0 i x = 0 ∧ ric1 m γ i 0 x = 0 := by
  rw [ric1_omega m γ hx, ric1_omega m γ hx]
  fin_cases i
  all_goals first
    | (exfalso; exact hi rfl)
    | (simp +decide only [Fin.sum_univ_four, C1d, etaD, hd, hU, sp, dl, Fin.isValue, ↓reduceIte]
       constructor <;> norm_num <;> ring)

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

theorem linearVacuum_zero (γ : ℝ) : LinearVacuum 0 γ := by
  intro x hx μ ν
  rw [ric1_omega 0 γ hx]
  simp [C1d, hU]

theorem linearVacuum_of_gamma_one (m : ℝ) : LinearVacuum m 1 := by
  intro x hx μ ν
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
  · subst hμ hν; rw [ric1_00 m 1 hx, lap_hU m hx]; ring
  · subst hμ; exact (ric1_0i m 1 hx ν hν).1
  · subst hν; exact (ric1_0i m 1 hx μ hμ).2
  · rw [ric1_spatial m 1 hx μ ν hμ hν, lap_hU m hx]; ring

theorem gamma_one_of_linearVacuum {m γ : ℝ} (hm : m ≠ 0) (hv : LinearVacuum m γ) : γ = 1 := by
  have h := hv _ (mem_Omega_axis (t := 0) one_pos) 1 1
  rw [ric1_axis m γ 0 1 one_pos] at h
  have h2 : (1 - γ) * m = 0 := by linarith [h]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hm

end AtlasLightBending.Proofs
end

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending
open AtlasLightBending.Proofs

theorem solution :
  ∀ m γ : ℝ,
    (∀ x ∈ Omega, pd 0 (pot m) x = 0 ∧ ∀ i : Fin 4, i ≠ 0 → pd i (pot m) x = -m * x i / rad x ^ 3) ∧
    (∀ x ∈ Omega, ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pd j (pd i (pot m)) x = m * (3 * x i * x j / rad x ^ 5 - (if i = j then 1 else 0) / rad x ^ 3)) ∧
    (∀ x ∈ Omega, pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x = 0) ∧
    (∀ x ∈ Omega,
      ric1 m γ 0 0 x = -(pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x) ∧
      (∀ i : Fin 4, i ≠ 0 → ric1 m γ 0 i x = 0 ∧ ric1 m γ i 0 x = 0) ∧
      (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        ric1 m γ i j x = (1 - γ) * pd j (pd i (pot m)) x - γ * (if i = j then 1 else 0) *
          (pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x))) ∧
    (∀ t a : ℝ, 0 < a → ric1 m γ 1 1 ![t, a, 0, 0] = 2 * (1 - γ) * m / a ^ 3) ∧
    (m = 0 → LinearVacuum m γ) ∧
    (m ≠ 0 → (LinearVacuum m γ ↔ γ = 1)) := by
  intro m γ
  refine ⟨fun x hx => ⟨?_, fun i hi => ?_⟩, fun x hx i j hi hj => ?_, fun x hx => ?_, fun x hx => ?_,
    fun t a ha => ric1_axis m γ t a ha, fun hm => ?_, fun hm => ⟨gamma_one_of_linearVacuum hm, ?_⟩⟩
  · rw [pd_pot m hx]; simp [gU, sp]
  · rw [pd_pot m hx]; simp [gU, sp, hi]
  · rw [pd_pd_pot m hx]; simp only [hU, sp, dl, hi, hj, ↓reduceIte]; ring
  · simp only [pd_pd_pot m hx]; exact lap_hU m hx
  · simp only [pd_pd_pot m hx]
    exact ⟨ric1_00 m γ hx, fun i hi => ric1_0i m γ hx i hi,
      fun i j hi hj => ric1_spatial m γ hx i j hi hj⟩
  · subst hm; exact linearVacuum_zero γ
  · rintro rfl; exact linearVacuum_of_gamma_one m
