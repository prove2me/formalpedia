-- Prove2me | solution 1 for RiemOpt.BFGS.gradient_dominance
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:15:52.264734+00:00
-- url     : https://prove2.me/submissions/e9c3ef66-2b40-41f4-801c-b181d2521cc1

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

open RiemOpt.BFGS in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (hR : IsRetraction R)
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f)
    (x x₀ xstar : M) (m : ℝ) (hm : 0 < m)
    (hC2 : ContDiff ℝ 2 (f ∘ R x))
    (hconv : Convex ℝ {q : TangentSpace 𝓘(ℝ, E) x | f (R x q) ≤ f x₀})
    (hlow : ∀ q : TangentSpace 𝓘(ℝ, E) x, f (R x q) ≤ f x₀ →
      ∀ v : TangentSpace 𝓘(ℝ, E) x, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f ∘ R x)) q v v)
    (hx : f x ≤ f x₀) (hmin : ∀ y : M, f xstar ≤ f y)
    (hreach : ∃ q : TangentSpace 𝓘(ℝ, E) x, R x q = xstar) :
    f x - f xstar ≤ ‖Df (E := E) f x‖ ^ 2 / (2 * m) := by
  obtain ⟨q, hq⟩ := hreach
  have h0 : (0 : TangentSpace 𝓘(ℝ, E) x) ∈ {q : TangentSpace 𝓘(ℝ, E) x | f (R x q) ≤ f x₀} := by
    show f (R x 0) ≤ f x₀
    rw [(hR x).2.1]; exact hx
  have hqS : q ∈ {q : TangentSpace 𝓘(ℝ, E) x | f (R x q) ≤ f x₀} := by
    show f (R x q) ≤ f x₀
    rw [hq]; exact (hmin x).trans hx
  have := BFGSAux.gd_abs hC2 hconv h0 hqS hm hlow
  rw [BFGSAux.Df_eq_fderiv0 f R hR hf x (hC2.differentiable (by norm_num))]
  have e0 : (f ∘ R x) 0 = f x := by simp [(hR x).2.1]
  have eq : (f ∘ R x) q = f xstar := by simp [hq]
  rw [e0, eq] at this
  exact this
