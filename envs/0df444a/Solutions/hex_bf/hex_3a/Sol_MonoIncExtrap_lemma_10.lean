-- Prove2me | solution 1 for MonoIncExtrap.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:23:23.059343+00:00
-- url     : https://prove2.me/submissions/dfac6324-3570-4d8b-b7b2-efea10ed70bd

import Definitions.hex_64.hex_db.Def_MonoIncExtrap_Algorithm2
import Theorems.hex_ff.hex_43.Thm_MonoIncExtrap_lemma_9
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rho_pos {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {z : E n}
    (h : Alg2.Standing B I z) (k : ℕ) : 0 < I.rho k :=
  mul_pos (by linarith [h.ρ0_ge]) (pow_pos (by linarith [h.ζ_gt]) _)

private theorem point_bounds {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v z w : E n}
    (h : Alg2.Standing B I v) {k : ℕ} (hw : IsResolventPoint (I.rho k) (sumOp I.F B) z w) :
    ‖w-v‖ ≤ ‖z-v‖ ∧ ‖z-w‖ ≤ ‖z-v‖ := by
  obtain ⟨b,hb,he⟩ := hw
  obtain ⟨d,hd,_⟩ := h.solution
  have hm := h.assumption.strong w ⟨b,hb⟩ v ⟨d,hd⟩ ((I.rho k)⁻¹ • (z-w)) ⟨b,hb,he⟩ 0 h.solution
  simp only [zero_mul, sub_zero, real_inner_smul_left] at hm
  have hi := nonneg_of_mul_nonneg_right hm (inv_pos.mpr (rho_pos h k))
  have he := norm_add_sq_real (z-w) (w-v)
  rw [sub_add_sub_cancel] at he
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    nlinarith [sq_nonneg ‖z-w‖, sq_nonneg ‖w-v‖]

private theorem global_radius {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {z c s} (hz : Alg2.IsPrefix I z c s) {k : ℕ} (hk : k ≤ s) :
    ‖z k-v‖ ≤ I.rbar v + I.Lam := by
  have hζ : 0 < I.ζ := by linarith [h.ζ_gt]
  have hr : I.ζ*I.σ < 1 := by have := (lt_div_iff₀ hζ).mp h.σ_lt; linarith
  have hp := mul_pos hζ h.σ_pos
  have hsum := geom_sum_mul (I.ζ*I.σ) k
  have hgeom : (∑ i ∈ Finset.range k, (I.ζ*I.σ)^i) ≤ 1/(1-I.σ*I.ζ) := by
    apply (le_div_iff₀ (by linarith)).2
    nlinarith only [hsum, (pow_pos hp k).le]
  have hb := (MonoIncExtrap.lemma_9 h hz).1 k hk
  rw [hz.z_zero] at hb
  apply hb.trans
  apply add_le_add_right
  simp only [Alg2.Input.rho, Alg2.Input.tau]
  simp_rw [show ∀ i : ℕ, I.ρ0 * I.ζ^i * (I.τ0 * I.σ^i) =
      I.ρ0*I.τ0*(I.ζ*I.σ)^i from fun i => by rw [mul_pow]; ring]
  rw [← Finset.mul_sum]
  change _ ≤ I.ρ0 * I.τ0 / (1-I.σ*I.ζ)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left hgeom
  exact mul_nonneg (by linarith [h.ρ0_ge]) h.τ0_pos.le

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg2.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg2.Standing B I xstar)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℕ} {s : ℕ}
    (hz : Alg2.IsPrefix I z c s) {k : ℕ} (hk : k < s)
    {w : EuclideanSpace ℝ (Fin n)} (hw : IsResolventPoint (I.rho k) (sumOp I.F B) (z k) w)
    {LQ LQhat : ℝ} (hv : Alg2.ValidQ B I xstar LQ LQhat) :
    Alg1.setS B w ‖z k - w‖ I.ν ⊆ Alg2.setQ B I xstar ∧
    Alg1.setShat B w ‖z k - w‖ I.ν I.γ0 LQ ⊆ Alg2.setQhat B I xstar LQ ∧
    IsLipschitzOn (perturb I.F (I.rho k) (z k)) (Alg1.setS B w ‖z k - w‖ I.ν) LQ ∧
    IsLipschitzOn (perturb I.F (I.rho k) (z k)) (Alg1.setShat B w ‖z k - w‖ I.ν I.γ0 LQ)
      LQhat := by
  let A := I.rbar xstar + I.Lam
  let d := Real.sqrt (1-2*I.ν^2)
  have hzB := global_radius hI hz hk.le
  have hwB := (point_bounds hI hw).1.trans hzB
  have hrB := (point_bounds hI hw).2.trans hzB
  have shift (C : ℝ) (hC : 0 ≤ C) : ballIn B w (C*‖z k-w‖) ⊆ ballIn B xstar ((C+1)*A) := by
    intro y hy
    refine ⟨hy.1,?_⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub y w xstar
    have hb : ‖y-w‖ ≤ C*‖z k-w‖ := hy.2
    change ‖y-xstar‖ ≤ (C+1)*(I.rbar xstar + I.Lam)
    linarith [mul_le_mul_of_nonneg_left hrB hC]
  have subS : Alg1.setS B w ‖z k-w‖ I.ν ⊆ Alg2.setQ B I xstar := by
    simpa only [Alg1.setS,Alg2.setQ,one_div_mul_eq_div,A,d,Alg2.Input.Lam] using
      shift (1/d) (by dsimp [d]; positivity)
  have subH : Alg1.setShat B w ‖z k-w‖ I.ν I.γ0 LQ ⊆ Alg2.setQhat B I xstar LQ := by
    have hc : 0 ≤ (5+9*I.γ0*LQ)/(3*d) := by have := hI.γ0_pos; have := hv.1; dsimp [d]; positivity
    simpa only [Alg1.setShat,Alg2.setQhat,div_mul_eq_mul_div,A,d,Alg2.Input.Lam] using shift _ hc
  exact ⟨subS,subH,fun x hx y hy => (hv.2.2 k (z k)).1 x (subS hx) y (subS hy),
    fun x hx y hy => (hv.2.2 k (z k)).2 x (subH hx) y (subH hy)⟩
