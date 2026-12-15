-- Prove2me | solution 1 for RiemOpt.BFGS.rate_display
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:29:29.791919+00:00
-- url     : https://prove2.me/submissions/e224c42b-87e3-41e6-ba5c-df81c531e010

import Mathlib
import Definitions.hex_60.hex_dc.Def_RiemOpt_BFGS_Setting

open Bundle Manifold
open scoped ContDiff


namespace BFGSAux

theorem mono01 {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ φ' t) : ∀ τ ∈ Set.Icc (0:ℝ) 1, φ 0 ≤ φ τ := by
  intro τ hτ
  have hm : MonotoneOn φ (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).hasDerivWithinAt) (fun t ht ↦ h t (interior_subset ht))
  exact hm (by simp) hτ hτ.1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_line_fderiv {g : V → ℝ} (hg : ContDiff ℝ 2 g) (s u : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (t • s) u) (fderiv ℝ (fderiv ℝ g) (t • s) s u) t := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ ↦ t • s) s t := by
    simpa using (hasDerivAt_id' t).smul_const s
  have h2 : HasDerivAt (fun t ↦ fderiv ℝ g (t • s)) (fderiv ℝ (fderiv ℝ g) (t • s) s) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t h2
  exact h3

theorem hasDerivAt_line {g : V → ℝ} (hg : ContDiff ℝ 2 g) (s : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (t • s)) (fderiv ℝ g (t • s) s) t := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ ↦ t • s) s t := by
    simpa using (hasDerivAt_id' t).smul_const s
  exact (hd _).hasFDerivAt.comp_hasDerivAt t h1

theorem symm_hess {g : V → ℝ} (hg : ContDiff ℝ 2 g) (q v w : V) :
    fderiv ℝ (fderiv ℝ g) q v w = fderiv ℝ (fderiv ℝ g) q w v := by
  have := (hg.contDiffAt (x := q)).isSymmSndFDerivAt (n := 2) (by simp)
  exact this v w

/-- Curvature-pair bounds from Hessian bounds along a segment. -/
theorem curv_abs {g : V → ℝ} (hg : ContDiff ℝ 2 g) {S : Set V} (hS : Convex ℝ S)
    (h0 : (0:V) ∈ S) {s : V} (hs : s ∈ S) {m Mc : ℝ} (hm : 0 ≤ m)
    (hH : ∀ q ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) q v v ∧
      fderiv ℝ (fderiv ℝ g) q v v ≤ Mc * ‖v‖ ^ 2) :
    m * ‖s‖ ^ 2 ≤ (fderiv ℝ g s - fderiv ℝ g 0) s ∧
    (fderiv ℝ g s - fderiv ℝ g 0) s ≤ Mc * ‖s‖ ^ 2 ∧
    ∀ v, ((fderiv ℝ g s - fderiv ℝ g 0) v) ^ 2 ≤
      Mc * ‖v‖ ^ 2 * (fderiv ℝ g s - fderiv ℝ g 0) s := by
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, t • s ∈ S := fun t ht ↦ hS.smul_mem_of_zero_mem h0 hs ht
  refine ⟨?_, ?_, ?_⟩
  · have := mono01 (φ := fun t ↦ fderiv ℝ g (t • s) s - t * (m * ‖s‖ ^ 2))
      (φ' := fun t ↦ fderiv ℝ (fderiv ℝ g) (t • s) s s - m * ‖s‖ ^ 2)
      (fun t ↦ by
        have := (hasDerivAt_line_fderiv hg s s t).sub ((hasDerivAt_id' t).mul_const (m * ‖s‖ ^ 2))
        exact this.congr_deriv (by simp))
      (fun t ht ↦ by have := (hH _ (hseg t ht) s).1; linarith) 1 (by simp)
    simp at this
    simp; linarith
  · have := mono01 (φ := fun t ↦ t * (Mc * ‖s‖ ^ 2) - fderiv ℝ g (t • s) s)
      (φ' := fun t ↦ Mc * ‖s‖ ^ 2 - fderiv ℝ (fderiv ℝ g) (t • s) s s)
      (fun t ↦ by
        have := ((hasDerivAt_id' t).mul_const (Mc * ‖s‖ ^ 2)).sub (hasDerivAt_line_fderiv hg s s t)
        exact this.congr_deriv (by simp))
      (fun t ht ↦ by have := (hH _ (hseg t ht) s).2; linarith) 1 (by simp)
    simp at this
    simp; linarith
  · intro v
    set y := fderiv ℝ g s - fderiv ℝ g 0 with hy
    have key : ∀ l : ℝ, 0 ≤ (Mc * ‖v‖ ^ 2) * (l * l) + (-2 * y v) * l + y s := by
      intro l
      have := mono01 (φ := fun t ↦ fderiv ℝ g (t • s) (s - (2 * l) • v) + t * (l ^ 2 * (Mc * ‖v‖ ^ 2)))
        (φ' := fun t ↦ fderiv ℝ (fderiv ℝ g) (t • s) s (s - (2 * l) • v) + l ^ 2 * (Mc * ‖v‖ ^ 2))
        (fun t ↦ by
          have := (hasDerivAt_line_fderiv hg s (s - (2 * l) • v) t).add
            ((hasDerivAt_id' t).mul_const (l ^ 2 * (Mc * ‖v‖ ^ 2)))
          exact this.congr_deriv (by simp))
        (fun t ht ↦ by
          have hq := hseg t ht
          have h1 := (hH _ hq (s - l • v)).1
          have h2 := (hH _ hq v).2
          have hsym := symm_hess hg (t • s) v s
          simp only [map_sub, map_smul, sub_apply,
            smul_apply, smul_eq_mul] at h1 ⊢
          have : 0 ≤ m * ‖s - l • v‖ ^ 2 := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
          rw [hsym] at h1
          nlinarith) 1 (by simp)
      simp only [one_smul, zero_smul, one_mul, zero_mul, add_zero] at this
      have e : y (s - (2 * l) • v) = fderiv ℝ g s (s - (2 * l) • v) - fderiv ℝ g 0 (s - (2 * l) • v) := by
        simp [hy]
      simp only [map_sub, map_smul, smul_eq_mul] at e
      rw [map_sub, map_sub, map_smul, map_smul] at this
      simp only [smul_eq_mul] at this
      nlinarith
    have := discrim_le_zero key
    rw [discrim] at this
    nlinarith

/-- Second-order lower bound giving gradient dominance. -/
theorem gd_abs {g : V → ℝ} (hg : ContDiff ℝ 2 g) {S : Set V} (hS : Convex ℝ S)
    (h0 : (0:V) ∈ S) {q : V} (hq : q ∈ S) {m : ℝ} (hm : 0 < m)
    (hH : ∀ p ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) p v v) :
    g 0 - g q ≤ ‖fderiv ℝ g 0‖ ^ 2 / (2 * m) := by
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, t • q ∈ S := fun t ht ↦ hS.smul_mem_of_zero_mem h0 hq ht
  have hψ := mono01 (φ := fun t ↦ fderiv ℝ g (t • q) q - fderiv ℝ g 0 q - t * (m * ‖q‖ ^ 2))
      (φ' := fun t ↦ fderiv ℝ (fderiv ℝ g) (t • q) q q - m * ‖q‖ ^ 2)
      (fun t ↦ by
        have := ((hasDerivAt_line_fderiv hg q q t).sub_const (fderiv ℝ g 0 q)).sub
          ((hasDerivAt_id' t).mul_const (m * ‖q‖ ^ 2))
        exact this.congr_deriv (by simp))
      (fun t ht ↦ by have := hH _ (hseg t ht) q; linarith)
  have hφ := mono01 (φ := fun t ↦ g (t • q) - t * fderiv ℝ g 0 q - t ^ 2 / 2 * (m * ‖q‖ ^ 2))
      (φ' := fun t ↦ fderiv ℝ g (t • q) q - fderiv ℝ g 0 q - t * (m * ‖q‖ ^ 2))
      (fun t ↦ by
        have := ((hasDerivAt_line hg q t).sub ((hasDerivAt_id' t).mul_const (fderiv ℝ g 0 q))).sub
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (m * ‖q‖ ^ 2))
        exact this.congr_deriv (by simp))
      (fun t ht ↦ by have := hψ t ht; simpa using this) 1 (by simp)
  simp at hφ
  have hle : |fderiv ℝ g 0 q| ≤ ‖fderiv ℝ g 0‖ * ‖q‖ := by
    have := (fderiv ℝ g 0).le_opNorm q
    rwa [Real.norm_eq_abs] at this
  have hab := neg_abs_le (fderiv ℝ g 0 q)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖fderiv ℝ g 0‖ - m * ‖q‖), norm_nonneg q, norm_nonneg (fderiv ℝ g 0)]

end BFGSAux


namespace BFGSAux

theorem upd_coercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Bf : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ v w, Bf v w = Bf w v) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ Bf v v) (s : V) (hs : s ≠ 0) (y : V →L[ℝ] ℝ) (hys : 0 < y s) :
    ∃ c' > 0, ∀ v, c' * ‖v‖ ^ 2 ≤
      Bf v v - Bf s v * Bf s v / Bf s s + y v * y v / y s := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have ha : 0 < Bf s s := lt_of_lt_of_le (by positivity) (hcoer s)
  set a := Bf s s with ha_def
  set b := y s with hb_def
  set L := ‖y‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set c₀ := min (c / 2) (min (b / 4) (c * b ^ 2 / (8 * (L + 1) ^ 2))) with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]; apply lt_min (by positivity); apply lt_min (by positivity); positivity
  have hc₀1 : c₀ ≤ c / 2 := min_le_left _ _
  have hc₀2 : c₀ ≤ b / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀3 : c₀ ≤ c * b ^ 2 / (8 * (L + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₀ / (2 * (1 + ‖s‖ ^ 2)), by positivity, ?_⟩
  intro v
  set t := Bf s v / a with ht
  set w := v - t • s with hw
  have hBw : Bf w w = Bf v v - Bf s v * Bf s v / a := by
    rw [hw]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hsym v s, ht]
    field_simp
    ring
  have hyv : y v = t * b + y w := by
    rw [hw]; simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hyw : |y w| ≤ L * ‖w‖ := by
    have := y.le_opNorm w; rwa [Real.norm_eq_abs] at this
  have hQ : c₀ * (‖w‖ ^ 2 + t ^ 2) ≤ c * ‖w‖ ^ 2 + y v * y v / b := by
    have hwn : 0 ≤ ‖w‖ ^ 2 := by positivity
    have hdiv : 0 ≤ y v * y v / b := div_nonneg (mul_self_nonneg _) hys.le
    by_cases hcase : |y w| ≤ |t * b| / 2
    · have h1 : |t * b| / 2 ≤ |y v| := by
        rw [hyv]
        have := abs_sub_abs_le_abs_sub (t * b) (-(y w))
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
      have h2 : (|t * b| / 2) ^ 2 ≤ |y v| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, sq_abs, sq_abs, mul_pow] at h2
      have h3 : t ^ 2 * b / 4 ≤ y v * y v / b := by
        rw [le_div_iff₀ hys]; nlinarith
      have h4 : c₀ * t ^ 2 ≤ b / 4 * t ^ 2 := mul_le_mul_of_nonneg_right hc₀2 (sq_nonneg t)
      have h5 : c₀ * ‖w‖ ^ 2 ≤ c / 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hc₀1 hwn
      nlinarith
    · push Not at hcase
      have h1 : |t * b| < 2 * ((L + 1) * ‖w‖) := by nlinarith [norm_nonneg w]
      have h2 : (t * b) ^ 2 ≤ (2 * ((L + 1) * ‖w‖)) ^ 2 := by
        rw [← sq_abs (t * b)]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
      have h4 : c₀ * t ^ 2 ≤ c * b ^ 2 / (8 * (L + 1) ^ 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hc₀3 (sq_nonneg t)
      have h6 : c * b ^ 2 / (8 * (L + 1) ^ 2) * t ^ 2 ≤ c / 2 * ‖w‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : c * (t * b) ^ 2 ≤ c * (2 * ((L + 1) * ‖w‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hc.le
        nlinarith
      have h5 : c₀ * ‖w‖ ^ 2 ≤ c / 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hc₀1 hwn
      nlinarith
  have hv : ‖v‖ ^ 2 ≤ 2 * (1 + ‖s‖ ^ 2) * (‖w‖ ^ 2 + t ^ 2) := by
    have : v = w + t • s := by rw [hw]; abel
    have hn : ‖v‖ ≤ ‖w‖ + |t| * ‖s‖ := by
      rw [this]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖v‖ ^ 2 ≤ (‖w‖ + |t| * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h3 : (‖w‖ + |t| * ‖s‖) ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * (t ^ 2 * ‖s‖ ^ 2) := by
      have h4 := sq_nonneg (‖w‖ - |t| * ‖s‖)
      have h5 : (|t| * ‖s‖) ^ 2 = t ^ 2 * ‖s‖ ^ 2 := by rw [mul_pow, sq_abs]
      have e1 : (‖w‖ + |t| * ‖s‖) ^ 2 = ‖w‖ ^ 2 + 2 * (‖w‖ * (|t| * ‖s‖)) + (|t| * ‖s‖) ^ 2 := by ring
      have e2 : (‖w‖ - |t| * ‖s‖) ^ 2 = ‖w‖ ^ 2 - 2 * (‖w‖ * (|t| * ‖s‖)) + (|t| * ‖s‖) ^ 2 := by ring
      linarith
    have h6 : 0 ≤ ‖w‖ ^ 2 * ‖s‖ ^ 2 := by positivity
    have h7 : 0 ≤ t ^ 2 := sq_nonneg t
    have h8 : 2 * (1 + ‖s‖ ^ 2) * (‖w‖ ^ 2 + t ^ 2) =
      2 * ‖w‖ ^ 2 + 2 * (t ^ 2 * ‖s‖ ^ 2) + 2 * (‖w‖ ^ 2 * ‖s‖ ^ 2) + 2 * t ^ 2 := by ring
    linarith
  have hfin : c₀ / (2 * (1 + ‖s‖ ^ 2)) * ‖v‖ ^ 2 ≤ c₀ * (‖w‖ ^ 2 + t ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hv hc₀pos.le
    exact this.trans (le_of_eq (by ring))
  have hcw := hcoer w
  rw [hBw] at hcw
  linarith

end BFGSAux

namespace BFGSAux

open RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- identity from `E` to the tangent space -/
noncomputable def idT (x : M) : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x where
  toFun := fun v => v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_id

theorem chain_aux (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (hR : IsRetraction R) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f) (x : M)
    (hC : Differentiable ℝ (f ∘ R x)) (s v : TangentSpace 𝓘(ℝ, E) x) :
    Df f (R x s) (transport R x s v) = fderiv ℝ (f ∘ R x) s v := by
  set s' : E := s with hs'
  have hRd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E ↦ R x w) s' :=
    ((hR x).1.mdifferentiable (by simp)) s'
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ (fun w : E ↦ R x w)) s' =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (R x s')).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E ↦ R x w) s') :=
    mfderiv_comp s' (hf _) hRd
  rw [mfderiv_eq_fderiv] at h1
  have h2 : HasFDerivAt (f ∘ (fun w : E ↦ R x w)) ((fderiv ℝ (f ∘ R x) s).comp (idT x)) s' := by
    have := (hC s).hasFDerivAt.comp s' (idT x).hasFDerivAt
    exact this
  rw [h2.fderiv] at h1
  have h3 := congrArg (fun L => L v) h1
  exact h3.symm

theorem Df_eq_fderiv0 (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (hR : IsRetraction R) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f) (x : M)
    (hC : Differentiable ℝ (f ∘ R x)) :
    Df f x = fderiv ℝ (f ∘ R x) 0 := by
  ext v
  have h := chain_aux f R hR hf x hC 0 v
  have ht : transport R x 0 v = v := (hR x).2.2 v
  rw [ht] at h
  rw [← h]
  have key : ∀ y : M, R x 0 = y → Df f y v = Df f (R x 0) v := by
    intro y hy; subst hy; rfl
  exact key x (hR x).2.1

end BFGSAux
namespace BFGSAux

open RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

section run
variable {f : M → ℝ} {R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M} {c₁ c₂ : ℝ}
    {x : ℕ → M} {p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)} {α : ℕ → ℝ}
    {B : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] ℝ}
    {T : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1))}

theorem run_Dfx (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    Df f (x k) = fderiv ℝ (f ∘ R (x k)) 0 :=
  Df_eq_fderiv0 f R hrun.isRetraction hrun.differentiable (x k)
    ((hrun.contDiff_comp k).differentiable (by norm_num))

theorem run_wolfe2 (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    c₂ * Df f (x k) (p k) ≤ fderiv ℝ (f ∘ R (x k)) (sVec x p α k) (p k) := by
  have h := (hrun.wolfe k).2
  rw [chain_aux f R hrun.isRetraction hrun.differentiable (x k)
    ((hrun.contDiff_comp k).differentiable (by norm_num))] at h
  exact h

theorem run_Bpp (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    Df f (x k) (p k) = - B k (p k) (p k) := by
  rw [hrun.direction k (p k)]; ring

theorem run_yp (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    (1 - c₂) * B k (p k) (p k) ≤ yVec f R x p α k (p k) := by
  have h1 := run_wolfe2 hrun k
  have h2 := run_Bpp hrun k
  have h3 : yVec f R x p α k (p k) =
      fderiv ℝ (f ∘ R (x k)) (sVec x p α k) (p k) - fderiv ℝ (f ∘ R (x k)) 0 (p k) := by
    simp [yVec]
  rw [h3, ← run_Dfx hrun k]
  rw [h2] at h1 ⊢
  nlinarith

theorem run_p_ne (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) : p k ≠ 0 := by
  intro h
  apply hrun.nonstationary k
  ext v
  have := hrun.direction k v
  rw [h, map_zero] at this
  simp only [ContinuousLinearMap.zero_apply] at this
  simp only [ContinuousLinearMap.zero_apply]
  linarith

theorem run_s_eq (k : ℕ) : sVec x p α k = α k • p k := rfl

theorem run_ys (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    yVec f R x p α k (sVec x p α k) = α k * yVec f R x p α k (p k) := by
  rw [run_s_eq, map_smul, smul_eq_mul]

theorem run_pd (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v) :
    ∀ k, (∀ v w, B k v w = B k w v) ∧ ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ B k v v := by
  intro k
  induction k with
  | zero => exact ⟨hB0symm, hB0⟩
  | succ k ih =>
    obtain ⟨hsym, c, hc, hcoer⟩ := ih
    have hpn := run_p_ne hrun k
    have hBpp : 0 < B k (p k) (p k) :=
      lt_of_lt_of_le (by have := norm_pos_iff.mpr hpn; positivity) (hcoer (p k))
    have hys : 0 < yVec f R x p α k (sVec x p α k) := by
      rw [run_ys hrun]
      have := run_yp hrun k
      have h1 : 0 < 1 - c₂ := by linarith [hrun.c₂_lt_one]
      have := hrun.step_pos k
      have : 0 < (1 - c₂) * B k (p k) (p k) := by positivity
      apply mul_pos (hrun.step_pos k); linarith
    have hsn : sVec x p α k ≠ 0 := by
      rw [run_s_eq]; exact smul_ne_zero (hrun.step_pos k).ne' hpn
    obtain ⟨c', hc', hQ⟩ := upd_coercive (B k) hsym hc hcoer (sVec x p α k) hsn
      (yVec f R x p α k) hys
    refine ⟨?_, ?_⟩
    · intro u u'
      have e1 : u = T k ((T k).symm u) := by simp
      have e2 : u' = T k ((T k).symm u') := by simp
      rw [e1, e2, hrun.update, hrun.update, hsym ((T k).symm u) ((T k).symm u')]
      ring
    · set N := ‖((T k : TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1))))‖
      refine ⟨c' / (N ^ 2 + 1), by positivity, ?_⟩
      intro u
      set a := (T k).symm u
      have e1 : u = T k a := by simp [a]
      have hn : ‖u‖ ≤ N * ‖a‖ := by
        rw [e1]
        exact (T k : TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1))).le_opNorm a
      have hn2 : ‖u‖ ^ 2 ≤ (N ^ 2 + 1) * ‖a‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rw [mul_pow] at this
        nlinarith [sq_nonneg ‖a‖]
      have hQa := hQ a
      have hBu : B (k + 1) u u = B k a a - B k (sVec x p α k) a * B k (sVec x p α k) a /
          B k (sVec x p α k) (sVec x p α k) + yVec f R x p α k a * yVec f R x p α k a /
          yVec f R x p α k (sVec x p α k) := by
        conv_lhs => rw [e1]
        rw [hrun.update]
      rw [hBu]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hn2 hc'.le
      nlinarith
end run

end BFGSAux
namespace BFGSAux

open RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

section run2
variable {f : M → ℝ} {R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M} {c₁ c₂ : ℝ}
    {x : ℕ → M} {p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)} {α : ℕ → ℝ}
    {B : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] ℝ}
    {T : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1))}

theorem run_Bpp_pos (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v) (k : ℕ) :
    0 < B k (p k) (p k) := by
  obtain ⟨_, c, hc, hcoer⟩ := run_pd hrun hB0symm hB0 k
  have hpn := run_p_ne hrun k
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hpn; positivity) (hcoer (p k))

theorem run_descent (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - c₁ * α k * B k (p k) (p k) := by
  have h := (hrun.wolfe k).1
  rw [← hrun.step k, run_Bpp hrun k] at h
  linarith

theorem run_le_x0 (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v) :
    ∀ k, f (x k) ≤ f (x 0) := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 := run_descent hrun k
    have h2 := run_Bpp_pos hrun hB0symm hB0 k
    have : 0 ≤ c₁ * α k * B k (p k) (p k) :=
      mul_nonneg (mul_nonneg hrun.c₁_pos.le (hrun.step_pos k).le) h2.le
    linarith

theorem run_zero_mem (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v) (k : ℕ) :
    (0 : TangentSpace 𝓘(ℝ, E) (x k)) ∈
      {q : TangentSpace 𝓘(ℝ, E) (x k) | f (R (x k) q) ≤ f (x 0)} := by
  show f (R (x k) 0) ≤ f (x 0)
  rw [(hrun.isRetraction (x k)).2.1]
  exact run_le_x0 hrun hB0symm hB0 k

theorem run_s_mem (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v) (k : ℕ) :
    sVec x p α k ∈
      {q : TangentSpace 𝓘(ℝ, E) (x k) | f (R (x k) q) ≤ f (x 0)} := by
  show f (R (x k) (α k • p k)) ≤ f (x 0)
  rw [← hrun.step k]
  exact run_le_x0 hrun hB0symm hB0 (k + 1)

theorem run_curv (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v)
    {m Mc : ℝ} (hconv : UniformlyConvexOnSublevel f R x m Mc) (k : ℕ) :
    m * ‖sVec x p α k‖ ^ 2 ≤ yVec f R x p α k (sVec x p α k) ∧
    yVec f R x p α k (sVec x p α k) ≤ Mc * ‖sVec x p α k‖ ^ 2 ∧
    ∀ v, (yVec f R x p α k v) ^ 2 ≤ Mc * ‖v‖ ^ 2 * yVec f R x p α k (sVec x p α k) :=
  curv_abs (hrun.contDiff_comp k) (hconv.2.2 k).1 (run_zero_mem hrun hB0symm hB0 k)
    (run_s_mem hrun hB0symm hB0 k) hconv.1.le (fun q hq v ↦ (hconv.2.2 k).2 q hq v)

end run2

end BFGSAux
namespace BFGSAux

open RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

section rate
variable {f : M → ℝ} {R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M} {c₁ c₂ : ℝ}
    {x : ℕ → M} {p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)} {α : ℕ → ℝ}
    {B : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] ℝ}
    {T : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1))}

theorem run_Bp_eq (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    B k (p k) = - Df f (x k) := by
  ext v; rw [hrun.direction k v]; rfl

theorem clm_norm_smul_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {a : ℝ} (ha : 0 < a) : ‖a • L‖ = a * ‖L‖ := by
  apply le_antisymm
  · have := ContinuousLinearMap.opNorm_smul_le a L
    rwa [Real.norm_eq_abs, abs_of_pos ha] at this
  · have := ContinuousLinearMap.opNorm_smul_le a⁻¹ (a • L)
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)] at this
    calc a * ‖L‖ ≤ a * (a⁻¹ * ‖a • L‖) := mul_le_mul_of_nonneg_left this ha.le
      _ = ‖a • L‖ := by field_simp

theorem aux_c12 {c₁ c₂ : ℝ} (h : c₁ < c₂) (hc₂ : 0 < 1 - c₂) : c₁ * (1 - c₂) ≤ 1 / 4 := by
  have h1 : c₁ * (1 - c₂) ≤ c₂ * (1 - c₂) := mul_le_mul_of_nonneg_right h.le hc₂.le
  have h2 := sq_nonneg (c₂ - 1 / 2)
  have h3 : c₂ * (1 - c₂) = 1 / 4 - (c₂ - 1 / 2) ^ 2 := by ring
  linarith

theorem run_cos (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    cosTheta x p α B k = B k (p k) (p k) / (‖p k‖ * ‖B k (p k)‖) := by
  have hα := hrun.step_pos k
  unfold cosTheta
  rw [run_s_eq, map_smul, map_smul, clm_norm_smul_pos _ hα, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show α k * (α k * (B k (p k)) (p k)) = (α k * α k) * B k (p k) (p k) by ring,
    show α k * ‖p k‖ * (α k * ‖B k (p k)‖) = (α k * α k) * (‖p k‖ * ‖B k (p k)‖) by ring,
    mul_div_mul_left _ _ (by positivity)]

theorem run_rq (hrun : IsBFGSRun f R c₁ c₂ x p α B T) (k : ℕ) :
    rayleighQ x p α B k = B k (p k) (p k) / ‖p k‖ ^ 2 := by
  have hα := hrun.step_pos k
  unfold rayleighQ
  rw [run_s_eq, map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show α k * (α k * (B k (p k)) (p k)) = (α k ^ 2) * B k (p k) (p k) by ring,
    mul_pow, mul_div_mul_left _ _ (by positivity)]

end rate

end BFGSAux

open RiemOpt.BFGS in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (c₁ c₂ : ℝ)
    (x : ℕ → M) (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (α : ℕ → ℝ)
    (B : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] ℝ)
    (T : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1)))
    (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hiso : ∀ k (v : TangentSpace 𝓘(ℝ, E) (x k)), ‖T k v‖ = ‖v‖)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v)
    (m Mc : ℝ) (hconv : UniformlyConvexOnSublevel f R x m Mc)
    (xstar : M) (hmin : ∀ y : M, f xstar ≤ f y)
    (hreach : ∀ k, ∃ q : TangentSpace 𝓘(ℝ, E) (x k), R (x k) q = xstar)
    (r κ ρ σ : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hgood : HasGoodIndices (cosTheta x p α B) (rayleighQ x p α B) r κ ρ σ) :
    ∀ k : ℕ, f (x (k + 1)) - f xstar ≤
      (1 - (1 - c₂) / Mc * c₁ * (κ ^ 2 * ρ / σ) * (2 * m)) ^ ⌊r * (k + 1)⌋₊ *
        (f (x 0) - f xstar) := by
  set a := 1 - (1 - c₂) / Mc * c₁ * (κ ^ 2 * ρ / σ) * (2 * m) with ha
  set e : ℕ → ℝ := fun i ↦ f (x i) - f xstar with he
  have hm := hconv.1
  have hMc : 0 < Mc := hconv.1.trans hconv.2.1
  have hc₁ := hrun.c₁_pos
  have hc₂ : 0 < 1 - c₂ := by linarith [hrun.c₂_lt_one]
  have he0 : ∀ i, 0 ≤ e i := fun i ↦ by simp only [he]; linarith [hmin (x i)]
  have hdesc : ∀ i, e (i + 1) ≤ e i - c₁ * α i * B i (p i) (p i) := fun i ↦ by
    simp only [he]; linarith [BFGSAux.run_descent hrun i]
  have hdec0 : ∀ i, e (i + 1) ≤ e i := fun i ↦ by
    have := hdesc i
    have h2 := BFGSAux.run_Bpp_pos hrun hB0symm hB0 i
    have : 0 ≤ c₁ * α i * B i (p i) (p i) :=
      mul_nonneg (mul_nonneg hc₁.le (hrun.step_pos i).le) h2.le
    linarith
  have hgoodstep : ∀ i, (κ ≤ cosTheta x p α B i ∧
      ρ ≤ rayleighQ x p α B i / cosTheta x p α B i ∧
      rayleighQ x p α B i / cosTheta x p α B i ≤ σ) → e (i + 1) ≤ a * e i ∧ 0 ≤ a := by
    rintro i ⟨h1, h2, h3⟩
    set P := B i (p i) (p i) with hP
    set n := ‖p i‖ with hn
    set G := ‖B i (p i)‖ with hG
    have hPpos : 0 < P := BFGSAux.run_Bpp_pos hrun hB0symm hB0 i
    have hnpos : 0 < n := norm_pos_iff.mpr (BFGSAux.run_p_ne hrun i)
    have hPle : P ≤ n * G := by
      have := (B i (p i)).le_opNorm (p i)
      rw [Real.norm_eq_abs] at this
      have := le_abs_self P
      nlinarith
    have hGpos : 0 < G := by
      by_contra hc; push Not at hc; nlinarith
    have hcos : cosTheta x p α B i = P / (n * G) := BFGSAux.run_cos hrun i
    have hcos1 : cosTheta x p α B i ≤ 1 := by
      rw [hcos, div_le_one (by positivity)]; exact hPle
    have hρσ : ρ / σ ≤ 1 := by rw [div_le_one hσ]; linarith
    have hk2 : κ ^ 2 * ρ / σ ≤ cosTheta x p α B i ^ 2 := by
      have : κ ^ 2 ≤ cosTheta x p α B i ^ 2 := pow_le_pow_left₀ hκ.le h1 2
      rw [mul_div_assoc]
      have : 0 ≤ ρ / σ := by positivity
      nlinarith
    have hk2' : 0 ≤ κ ^ 2 * ρ / σ := by positivity
    -- gradient dominance at x i
    have hgd : 2 * m * e i ≤ G ^ 2 := by
      obtain ⟨q, hq⟩ := hreach i
      have hqS : q ∈ {q : TangentSpace 𝓘(ℝ, E) (x i) | f (R (x i) q) ≤ f (x 0)} := by
        show f (R (x i) q) ≤ f (x 0)
        rw [hq]; exact (hmin _).trans (BFGSAux.run_le_x0 hrun hB0symm hB0 i)
      have := BFGSAux.gd_abs (hrun.contDiff_comp i) (hconv.2.2 i).1
        (BFGSAux.run_zero_mem hrun hB0symm hB0 i) hqS hm
        (fun q hq v ↦ ((hconv.2.2 i).2 q hq v).1)
      rw [← BFGSAux.run_Dfx hrun i] at this
      have hDG : ‖Df (E := E) f (x i)‖ = G := by
        rw [hG, BFGSAux.run_Bp_eq hrun i, ContinuousLinearMap.opNorm_neg]
      rw [hDG] at this
      have e0 : (f ∘ R (x i)) 0 = f (x i) := by simp [(hrun.isRetraction (x i)).2.1]
      have eq : (f ∘ R (x i)) q = f xstar := by simp [hq]
      rw [e0, eq, le_div_iff₀ (by positivity)] at this
      simp only [he]; linarith
    -- step length
    have hαlow : (1 - c₂) / Mc * (P / n ^ 2) ≤ α i := by
      obtain ⟨-, h2, -⟩ := BFGSAux.run_curv hrun hB0symm hB0 hconv i
      have hα := hrun.step_pos i
      have hyp := BFGSAux.run_yp hrun i
      rw [BFGSAux.run_ys hrun i, BFGSAux.run_s_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα] at h2
      have h3 : yVec f R x p α i (p i) ≤ Mc * α i * ‖p i‖ ^ 2 := by
        have : α i * yVec f R x p α i (p i) ≤ α i * (Mc * α i * ‖p i‖ ^ 2) := by
          calc _ ≤ _ := h2
            _ = _ := by ring
        exact le_of_mul_le_mul_left this hα
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      nlinarith
    -- decrease
    set A := (1 - c₂) / Mc * c₁ with hA
    have hApos : 0 < A := by positivity
    have hcosG : cosTheta x p α B i * G = P / n := by
      rw [hcos]; field_simp
    have hdecr : A * cosTheta x p α B i ^ 2 * G ^ 2 ≤ c₁ * α i * P := by
      have : A * cosTheta x p α B i ^ 2 * G ^ 2 = c₁ * ((1 - c₂) / Mc * (P / n ^ 2)) * P := by
        rw [show A * cosTheta x p α B i ^ 2 * G ^ 2 = A * (cosTheta x p α B i * G) ^ 2 by ring,
          hcosG, hA]
        field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left hαlow hc₁.le
      nlinarith
    have hK : A * (κ ^ 2 * ρ / σ) * (2 * m) * e i ≤ c₁ * α i * P := by
      have h1 : A * (κ ^ 2 * ρ / σ) * (2 * m * e i) ≤ A * (κ ^ 2 * ρ / σ) * G ^ 2 :=
        mul_le_mul_of_nonneg_left hgd (by positivity)
      have h2 : A * (κ ^ 2 * ρ / σ) * G ^ 2 ≤ A * cosTheta x p α B i ^ 2 * G ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hk2 hApos.le
      calc _ = A * (κ ^ 2 * ρ / σ) * (2 * m * e i) := by ring
        _ ≤ _ := h1.trans (h2.trans hdecr)
    refine ⟨?_, ?_⟩
    · have hd := hdesc i
      have hae : a * e i = e i - A * (κ ^ 2 * ρ / σ) * (2 * m) * e i := by rw [ha, hA]; ring
      rw [hae]; linarith
    · rw [ha]
      have hc12 : c₁ * (1 - c₂) ≤ 1 / 4 := BFGSAux.aux_c12 hrun.c₁_lt_c₂ hc₂
      have hcos2 : cosTheta x p α B i ^ 2 ≤ 1 := by
        have h0 : 0 ≤ cosTheta x p α B i := hκ.le.trans h1
        exact pow_le_one₀ h0 hcos1
      have hkk : κ ^ 2 * ρ / σ ≤ 1 := hk2.trans hcos2
      have hmM : m / Mc ≤ 1 := by rw [div_le_one hMc]; exact hconv.2.1.le
      have : (1 - c₂) / Mc * c₁ * (κ ^ 2 * ρ / σ) * (2 * m) =
          2 * (c₁ * (1 - c₂)) * (κ ^ 2 * ρ / σ) * (m / Mc) := by
        field_simp
      rw [this]
      have hp1 : 0 ≤ c₁ * (1 - c₂) := by positivity
      have hp2 : 0 ≤ m / Mc := by positivity
      have hX : (c₁ * (1 - c₂)) * (κ ^ 2 * ρ / σ) ≤ 1 / 4 :=
        calc _ ≤ (1 / 4) * 1 := mul_le_mul hc12 hkk hk2' (by norm_num)
          _ = 1 / 4 := by ring
      have hY : (c₁ * (1 - c₂)) * (κ ^ 2 * ρ / σ) * (m / Mc) ≤ 1 / 4 :=
        calc _ ≤ (1 / 4) * 1 := mul_le_mul hX hmM hp2 (by norm_num)
          _ = 1 / 4 := by ring
      have hZ : 2 * (c₁ * (1 - c₂)) * (κ ^ 2 * ρ / σ) * (m / Mc) =
        2 * ((c₁ * (1 - c₂)) * (κ ^ 2 * ρ / σ) * (m / Mc)) := by ring
      rw [hZ]; linarith
  have hind : ∀ N, ∀ I ⊆ Finset.range N, (∀ i ∈ I, κ ≤ cosTheta x p α B i ∧
      ρ ≤ rayleighQ x p α B i / cosTheta x p α B i ∧
      rayleighQ x p α B i / cosTheta x p α B i ≤ σ) → e N ≤ a ^ I.card * e 0 := by
    intro N
    induction N with
    | zero =>
      intro I hI _
      have : I = ∅ := by simpa using hI
      simp [this]
    | succ N ih =>
      intro I hI hIg
      by_cases hN : N ∈ I
      · have hsub : I.erase N ⊆ Finset.range N := by
          intro i hi
          have := Finset.mem_erase.mp hi
          have h2 := Finset.mem_range.mp (hI this.2)
          exact Finset.mem_range.mpr (by omega)
        have h1 := ih (I.erase N) hsub (fun i hi ↦ hIg i (Finset.mem_of_mem_erase hi))
        obtain ⟨h2, ha0⟩ := hgoodstep N (hIg N hN)
        have hc : I.card = (I.erase N).card + 1 := (Finset.card_erase_add_one hN).symm
        rw [hc, pow_succ]
        calc e (N + 1) ≤ a * e N := h2
          _ ≤ a * (a ^ (I.erase N).card * e 0) := mul_le_mul_of_nonneg_left h1 ha0
          _ = _ := by ring
      · have hsub : I ⊆ Finset.range N := by
          intro i hi
          have h2 := Finset.mem_range.mp (hI hi)
          have : i ≠ N := fun h ↦ hN (h ▸ hi)
          exact Finset.mem_range.mpr (by omega)
        exact (hdec0 N).trans (ih I hsub hIg)
  intro k
  obtain ⟨I, hI, hcard, hIg⟩ := hgood k
  have h1 := hind (k + 1) I hI hIg
  show e (k + 1) ≤ a ^ ⌊r * (k + 1)⌋₊ * e 0
  refine h1.trans ?_
  rcases I.eq_empty_or_nonempty with hIe | ⟨i, hi⟩
  · subst hIe
    simp at hcard
    rw [Nat.floor_eq_zero.mpr hcard]; simp
  · obtain ⟨-, ha0⟩ := hgoodstep i (hIg i hi)
    have ha1 : a ≤ 1 := by
      rw [ha]
      have : 0 ≤ (1 - c₂) / Mc * c₁ * (κ ^ 2 * ρ / σ) * (2 * m) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1 hcard) (he0 0)
