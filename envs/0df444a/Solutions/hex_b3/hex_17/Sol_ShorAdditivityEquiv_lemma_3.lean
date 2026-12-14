-- Prove2me | solution 1 for ShorAdditivityEquiv.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:44:51.853922+00:00
-- url     : https://prove2.me/submissions/c22f81c2-c4cd-4315-971d-cae84ce07296

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms

namespace ShorAdditivityEquiv
end ShorAdditivityEquiv

open ShorAdditivityEquiv

namespace P2M_b3173740

open scoped ComplexConjugate

set_option linter.unusedSectionVars false

variable {H : Type} [Fintype H] [DecidableEq H]

/-- `G M x y = Σ_a Σ_b M a b * (x b * conj (y a)) = ⟨y, M x⟩`. -/
noncomputable def G (M : Matrix H H ℂ) (x y : EuclideanSpace ℂ H) : ℂ :=
  ∑ a, ∑ b, M a b * (x b * conj (y a))

lemma trace_pd (M : Matrix H H ℂ) (x : EuclideanSpace ℂ H) :
    (M * pureDensity x).trace = G M x x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply, G]

lemma G_sub (M N : Matrix H H ℂ) (x y : EuclideanSpace ℂ H) :
    G (M - N) x y = G M x y - G N x y := by
  simp only [G, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma G_swap (M : Matrix H H ℂ) (hM : M.IsHermitian) (x y : EuclideanSpace ℂ H) :
    G M y x = conj (G M x y) := by
  simp only [G, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h : (starRingEnd ℂ) (M a b) = M b a := hM.apply b a
  simp only [h]
  ring

lemma trace_expand (M : Matrix H H ℂ) (v w : EuclideanSpace ℂ H) (c e : ℝ) :
    (M * pureDensity (((c : ℝ) : ℂ) • v + ((e : ℝ) : ℂ) • w)).trace =
      ((c : ℂ) ^ 2) * G M v v + ((c : ℂ) * e) * (G M v w + G M w v) +
        ((e : ℂ) ^ 2) * G M w w := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, G]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma re_expand (M : Matrix H H ℂ) (v w : EuclideanSpace ℂ H) (c e : ℝ) :
    (M * pureDensity (((c : ℝ) : ℂ) • v + ((e : ℝ) : ℂ) • w)).trace.re =
      c ^ 2 * (G M v v).re + c * e * (G M v w + G M w v).re + e ^ 2 * (G M w w).re := by
  rw [trace_expand]
  have h1 : ((c : ℂ) ^ 2) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((c : ℂ) * e) = ((c * e : ℝ) : ℂ) := by push_cast; ring
  have h3 : ((e : ℂ) ^ 2) = ((e ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, h3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

lemma hasDerivAt_c : HasDerivAt (fun ε : ℝ => Real.sqrt (1 - ε ^ 2)) 0 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => 1 - ε ^ 2) (-((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
  have h2 := h1.sqrt (by norm_num)
  simpa using h2

lemma deriv_expand (M : Matrix H H ℂ) (v w : EuclideanSpace ℂ H) :
    deriv (fun ε : ℝ =>
      (M * pureDensity (((Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) • v + ((ε : ℝ) : ℂ) • w)).trace.re) 0 =
      (G M v w + G M w v).re := by
  have hfun : (fun ε : ℝ =>
      (M * pureDensity (((Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) • v + ((ε : ℝ) : ℂ) • w)).trace.re) =
      fun ε : ℝ => Real.sqrt (1 - ε ^ 2) ^ 2 * (G M v v).re +
        Real.sqrt (1 - ε ^ 2) * ε * (G M v w + G M w v).re + ε ^ 2 * (G M w w).re := by
    funext ε
    exact re_expand M v w _ _
  rw [hfun]
  have hc := hasDerivAt_c
  have hA := (hc.pow 2).mul_const (G M v v).re
  have hB := (hc.mul (hasDerivAt_id' (0:ℝ))).mul_const (G M v w + G M w v).re
  have hD := (hasDerivAt_pow 2 (0:ℝ)).mul_const (G M w w).re
  have h := (hA.add hB).add hD
  have h2 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 - ε ^ 2) ^ 2 * (G M v v).re +
        Real.sqrt (1 - ε ^ 2) * ε * (G M v w + G M w v).re + ε ^ 2 * (G M w w).re) _ 0 :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun ε => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]))
  rw [h2.deriv]
  simp

end P2M_b3173740

open P2M_b3173740

open scoped ComplexConjugate in
theorem solution {H ι : Type} [Fintype H] [DecidableEq H] (v : ι → EuclideanSpace ℂ H)
    (hunit : ∀ i, ‖v i‖ = 1) (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (τ τ' : Matrix H H ℂ) (hτ : τ.IsHermitian) (hτ' : τ'.IsHermitian)
    (hval : ∀ i, (τ * pureDensity (v i)).trace.re = (τ' * pureDensity (v i)).trace.re)
    (hder : ∀ i, ∀ w : EuclideanSpace ℂ H, inner ℂ (v i) w = 0 →
      deriv (fun ε : ℝ =>
        (τ * pureDensity (((Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) • v i + ((ε : ℝ) : ℂ) • w)).trace.re) 0 =
      deriv (fun ε : ℝ =>
        (τ' * pureDensity (((Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) • v i + ((ε : ℝ) : ℂ) • w)).trace.re) 0) :
    τ = τ' := by
  set σ := τ - τ' with hσ
  have hσH : σ.IsHermitian := hτ.sub hτ'
  have key : ∀ i, Matrix.mulVec σ (v i).ofLp = 0 := by
    intro i
    -- `⟨v_i, σ v_i⟩ = 0`
    have h0 : G σ (v i) (v i) = 0 := by
      have hre : (G σ (v i) (v i)).re = 0 := by
        have := hval i
        rw [trace_pd, trace_pd] at this
        rw [hσ, G_sub, Complex.sub_re, this, sub_self]
      have him : (G σ (v i) (v i)).im = 0 := by
        have := G_swap σ hσH (v i) (v i)
        exact Complex.conj_eq_iff_im.mp this.symm
      exact Complex.ext hre him
    set w : EuclideanSpace ℂ H := WithLp.toLp 2 (Matrix.mulVec σ (v i).ofLp) with hw
    have hwa : ∀ a, w a = ∑ b, σ a b * v i b := by
      intro a
      rfl
    have horth : inner ℂ (v i) w = 0 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      rw [← h0]
      simp only [G, hwa, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hd := hder i w horth
    rw [deriv_expand, deriv_expand] at hd
    have hz : (G σ (v i) w + G σ w (v i)).re = 0 := by
      rw [hσ, G_sub, G_sub]
      have : (G τ (v i) w - G τ' (v i) w + (G τ w (v i) - G τ' w (v i))) =
          (G τ (v i) w + G τ w (v i)) - (G τ' (v i) w + G τ' w (v i)) := by ring
      rw [this, Complex.sub_re, hd, sub_self]
    rw [G_swap σ hσH (v i) w, Complex.add_re, Complex.conj_re] at hz
    have hG : G σ (v i) w = ∑ a, w a * conj (w a) := by
      simp only [G, hwa, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hsum : ∑ a, Complex.normSq (w a) = 0 := by
      have : (G σ (v i) w).re = ∑ a, Complex.normSq (w a) := by
        rw [hG, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Complex.mul_conj, Complex.ofReal_re]
      linarith
    funext a
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ Complex.normSq (w b) := fun b _ => Complex.normSq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a (Finset.mem_univ a)
    rw [Complex.normSq_eq_zero] at this
    exact this
  -- conclude `σ = 0` from the spanning hypothesis
  let L : EuclideanSpace ℂ H →ₗ[ℂ] (H → ℂ) :=
    (Matrix.toLin' σ).comp (WithLp.linearEquiv 2 ℂ (H → ℂ)).toLinearMap
  have hL : L = 0 := by
    apply LinearMap.ext_on_range hspan
    intro i
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      LinearMap.zero_apply]
    exact key i
  have hσ0 : σ = 0 := by
    ext a j
    have h1 := congrArg (fun f => f (WithLp.toLp 2 (Pi.single j 1))) hL
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      LinearMap.zero_apply] at h1
    have h2 := congrFun h1 a
    simpa [Matrix.mulVec_single_one] using h2
  exact sub_eq_zero.mp hσ0
