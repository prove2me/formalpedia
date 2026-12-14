-- Prove2me | solution 1 for BeyondKappaQLS.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:09:50.692193+00:00
-- url     : https://prove2.me/submissions/720e94e2-6a37-4b09-8820-adfd7c429dac

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
import Definitions.hex_d7.hex_28.Def_BeyondKappaQLS_PhaseCalc
open BeyondKappaQLS
set_option maxHeartbeats 1500000
private theorem vp_reflect_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (h : IsStarProjection P) :
    ((2 : ℂ) • P - 1) ∈ unitary (E →L[ℂ] E) := by
  let R := (2 : ℂ) • P - 1
  have hR : star R = R := by
    change star ((2 : ℂ) • P - 1) = _
    rw [two_smul, star_sub, star_add, h.isSelfAdjoint.star_eq, star_one]
    simp [R, two_smul]
  have hi : P*P = P := h.isIdempotentElem.eq
  have hsq : R*R = 1 := by
    calc
      R*R = (P*P-P)+(P*P-P)+(P*P-P)+(P*P-P)+1 := by
        simp only [R, two_smul]
        noncomm_ring
      _ = 1 := by simp [hi]
  exact ⟨by rw [hR]; exact hsq, by rw [hR]; exact hsq⟩

private theorem vp_half_chord (θ : ℝ) :
    ‖((1:ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ/2)| := by
  rw [norm_div, norm_sub_rev, mul_comm (θ : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs]
  norm_num

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P₀ P₁ : E →L[ℂ] E) (h₀ : IsStarProjection P₀)
    (h₁ : IsStarProjection P₁) (f : ℂ → ℝ)
    (hf : ∀ θ : ℝ, |f (Complex.exp (θ * Complex.I))| ≤ 1) :
    (∀ y : E, ‖phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) y‖ ≤
      circleSup (fun z => (f z : ℂ)) * ‖y‖) ∧
    (∀ y : E, P₀ y = y → P₁ y = 0 →
      phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) y = (f 1 : ℂ) • y) ∧
    (∀ z : E, ‖phaseApply (fun z => (f z : ℂ)) (walkCLM P₀ P₁) (P₀ (P₁ z))‖ ≤
      gval (fun z => (f z : ℂ)) * ‖P₁ z‖) := by
  classical
  let W := walkCLM P₀ P₁
  let F : ℂ → ℂ := fun z => (f z : ℂ)
  let d : ℂ → ℂ := fun z => (1-z)/2
  have hneg : (1 - (2:ℂ) • P₁) ∈ unitary (E →L[ℂ] E) := by
    have h := vp_reflect_unitary P₁ h₁
    have he : 1 - (2:ℂ) • P₁ = -((2:ℂ) • P₁ - 1) := (neg_sub _ _).symm
    rw [he]
    change star (-((2:ℂ) • P₁ - 1)) * (-((2:ℂ) • P₁ - 1)) = 1 ∧
      (-((2:ℂ) • P₁ - 1)) * star (-((2:ℂ) • P₁ - 1)) = 1
    simp only [star_neg, neg_mul_neg]
    exact h
  have hW : W ∈ unitary (E →L[ℂ] E) :=
    (unitary _).mul_mem (vp_reflect_unitary P₀ h₀) hneg
  have hn : IsStarNormal W := isStarNormal_of_mem_unitary hW
  have hfinite : (spectrum ℂ W).Finite := by
    let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
    rw [← show e (e.symm W) = W from e.apply_symm_apply W, AlgEquiv.spectrum_eq]
    exact Module.End.finite_spectrum (e.symm W)
  have hcont (g : ℂ → ℂ) : ContinuousOn g (spectrum ℂ W) := hfinite.continuousOn _
  have harg (x : ℂ) (hx : x ∈ spectrum ℂ W) :
      ∃ θ : ℝ, θ ∈ Set.Icc (-Real.pi) Real.pi ∧ Complex.exp ((θ:ℂ)*Complex.I) = x := by
    have h := spectrum.norm_eq_one_of_unitary hW hx
    refine ⟨x.arg, ⟨(Complex.neg_pi_lt_arg x).le, Complex.arg_le_pi x⟩, ?_⟩
    simpa [h] using Complex.norm_mul_exp_arg_mul_I x
  have hF (θ : ℝ) : ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖ ≤ 1 := by
    simpa [F, Complex.norm_real, Real.norm_eq_abs] using hf θ
  have hB₁ : BddAbove ((fun θ : ℝ => ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖) '' Set.Icc (-Real.pi) Real.pi) :=
    ⟨1, by rintro _ ⟨θ, hθ, rfl⟩; exact hF θ⟩
  let g : ℝ → ℝ := fun θ => ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖ * |Real.sin (θ/2)|
  have hB₂ : BddAbove (g '' Set.Icc (-Real.pi) Real.pi) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ,hθ,rfl⟩
    change _ * _ ≤ 1
    exact (mul_le_mul (hF θ) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hS : 0 ≤ circleSup F := (norm_nonneg _).trans (le_csSup hB₁ ⟨0,h0,rfl⟩)
  have hg : 0 ≤ gval F := (mul_nonneg (norm_nonneg _) (abs_nonneg _)).trans (le_csSup hB₂ ⟨0,h0,rfl⟩)
  have hnormF : ‖cfc F W‖ ≤ circleSup F := by
    apply norm_cfc_le hS
    intro x hx
    obtain ⟨θ,hθ,rfl⟩ := harg x hx
    exact le_csSup hB₁ ⟨θ,hθ,rfl⟩
  have hnormG : ‖cfc (fun x => F x * d x) W‖ ≤ gval F := by
    apply norm_cfc_le hg
    intro x hx
    obtain ⟨θ,hθ,rfl⟩ := harg x hx
    rw [norm_mul, show ‖d _‖ = |Real.sin (θ/2)| from vp_half_chord θ]
    exact le_csSup hB₂ ⟨θ,hθ,rfl⟩
  have hfix (y : E) (hy : W y = y) : cfc F W y = F 1 • y := by
    let K : ℂ → ℂ := fun x => (F x - F 1)/(x-1)
    have heq : cfc F W = cfc K W * (W-1) + F 1 • (1 : E →L[ℂ] E) := by
      have hcan : cfc (fun x : ℂ => x-1) W = W-1 := by
        rw [cfc_sub (f := fun x : ℂ => x) (g := fun _ => 1) (a := W) (hcont _) (hcont _),
          cfc_id' ℂ W hn, cfc_const_one ℂ W hn]
      have hconst : cfc (fun _ : ℂ => F 1 * 1) W = F 1 • (1 : E →L[ℂ] E) := by
        rw [cfc_const_mul _ _ W (hcont _), cfc_const_one ℂ W hn]
      rw [← hcan, ← cfc_mul _ _ W (hcont _) (hcont _),
        ← hconst, ← cfc_add W _ _ (hcont _) (hcont _)]
      apply cfc_congr
      intro x hx
      change F x = K x * (x-1) + F 1 * 1
      by_cases h : x=1
      · simp [h]
      · rw [show K x * (x-1) = F x - F 1 from div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
        ring
    rw [heq]
    change (cfc K W) (W y-y) + F 1 • y = _
    rw [hy, sub_self, map_zero, zero_add]
  have hd : cfc d W = (1/2:ℂ) • (1-W) := by
    have hcan : cfc (fun x : ℂ => 1-x) W = 1-W := by
      rw [cfc_sub (f := fun _ => 1) (g := fun x : ℂ => x) (a := W) (hcont _) (hcont _),
        cfc_id' ℂ W hn, cfc_const_one ℂ W hn]
    rw [← hcan, ← cfc_const_mul (1/2:ℂ) _ W (hcont _)]
    apply cfc_congr
    intro x _
    dsimp [d]
    ring
  refine ⟨?_,?_,?_⟩
  · intro y
    exact ((cfc F W).le_opNorm y).trans (mul_le_mul_of_nonneg_right hnormF (norm_nonneg _))
  · intro y hy₀ hy₁
    apply hfix y
    change (2:ℂ) • P₀ (y - (2:ℂ) • P₁ y) - (y - (2:ℂ) • P₁ y) = y
    rw [hy₁, smul_zero, sub_zero, hy₀, two_smul, add_sub_cancel_right]
  · intro z
    let u := P₁ z
    have h1 : P₁ u = u := by
      change (P₁*P₁) z = P₁ z
      rw [h₁.isIdempotentElem.eq]
    have hWu : W u = u - (2:ℂ) • P₀ u := by
      change (2:ℂ) • P₀ (u - (2:ℂ) • P₁ u) - (u - (2:ℂ) • P₁ u) = _
      rw [h1, show u - (2:ℂ) • u = -u by rw [two_smul]; abel, map_neg, smul_neg]
      abel
    have hu : cfc d W u = P₀ u := by
      rw [hd]
      change (1/2:ℂ) • (u-W u) = _
      rw [hWu, sub_sub_cancel, smul_smul]
      norm_num
    change ‖cfc F W (P₀ u)‖ ≤ gval F * ‖u‖
    rw [← hu]
    change ‖(cfc F W * cfc d W) u‖ ≤ _
    rw [← cfc_mul _ _ W (hcont _) (hcont _)]
    exact ((cfc (fun x => F x * d x) W).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hnormG (norm_nonneg _))
