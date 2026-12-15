-- Prove2me | solution 1 for SeqExpDiffusion.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:37:45.792307+00:00
-- url     : https://prove2.me/submissions/37f66d5d-99b3-4b65-a787-44bc97747acf

import Definitions.hex_f1.hex_19.Def_SeqExpDiffusion_gammaOf
import Definitions.hex_52.hex_ba.Def_SeqExpDiffusion_contValue

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def sedPhi1 (γ x : ℝ) : ℝ := (1 - x) ^ (1 - γ) * x ^ γ
noncomputable def sedPsi1 (γ x : ℝ) : ℝ := (1 - x) ^ (-γ) * x ^ (γ - 1) * (γ - x)
noncomputable def sedChi1 (γ x : ℝ) : ℝ := γ * (γ - 1) * ((1 - x) ^ (-γ - 1) * x ^ (γ - 2))

lemma sed_rp {y : ℝ} (hy : 0 < y) (p q : ℝ) (h : p + q = 0) : y ^ p * y ^ q = 1 := by
  rw [← Real.rpow_add hy, h, Real.rpow_zero]

lemma sedPhi1_hasDerivAt (γ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (sedPhi1 γ) (sedPsi1 γ x) x := by
  have h1 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := 1 - γ)
    (Or.inl (by simp; linarith))
  have h2 : HasDerivAt (fun y => y ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have := h1.mul h2
  have hfun : sedPhi1 γ = fun y => (1 - y) ^ (1 - γ) * y ^ γ := rfl
  rw [hfun]
  refine this.congr_deriv ?_
  unfold sedPsi1
  have hx1' : (0:ℝ) < 1 - x := by linarith
  have e1 : (1 - x) ^ (1 - γ - 1) = (1 - x) ^ (-γ) := by ring_nf
  have e2 : (1 - x) ^ (1 - γ) = (1 - x) ^ (-γ) * (1 - x) := by
    rw [← Real.rpow_add_one hx1'.ne']; ring_nf
  have e3 : x ^ γ = x ^ (γ - 1) * x := by rw [← Real.rpow_add_one hx0.ne']; ring_nf
  simp only [id]
  rw [e1, e2, e3]; ring

lemma sedPsi1_hasDerivAt (γ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (sedPsi1 γ) (sedChi1 γ x) x := by
  have hx1' : (0:ℝ) < 1 - x := by linarith
  have h1 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := -γ)
    (Or.inl (by simp; linarith))
  have h2 : HasDerivAt (fun y => y ^ (γ - 1)) ((γ - 1) * x ^ (γ - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h3 : HasDerivAt (fun y : ℝ => γ - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub γ
  have := (h1.mul h2).mul h3
  have hfun : sedPsi1 γ = fun y => (1 - y) ^ (-γ) * y ^ (γ - 1) * (γ - y) := rfl
  rw [hfun]
  refine this.congr_deriv ?_
  unfold sedChi1
  have e1 : (1 - x) ^ (-γ - 1) = (1 - x) ^ (-γ - 1) := rfl
  have e2 : (1 - x) ^ (-γ) = (1 - x) ^ (-γ - 1) * (1 - x) := by
    rw [← Real.rpow_add_one hx1'.ne']; ring_nf
  have e3 : x ^ (γ - 1) = x ^ (γ - 2) * x := by rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have e4 : x ^ (γ - 1 - 1) = x ^ (γ - 2) := by ring_nf
  simp only [id, Pi.mul_apply]
  rw [e4, e2, e3]; ring

lemma sedPhi1_eq (γ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sedPhi1 γ x = (1 - x) ^ (-γ - 1) * x ^ (γ - 2) * ((1 - x) ^ 2 * x ^ 2) := by
  have hx1' : (0:ℝ) < 1 - x := by linarith
  unfold sedPhi1
  have e2 : (1 - x) ^ (1 - γ) = (1 - x) ^ (-γ - 1) * (1 - x) ^ ((2:ℕ):ℝ) := by
    rw [← Real.rpow_add hx1']; ring_nf
  have e3 : x ^ γ = x ^ (γ - 2) * x ^ ((2:ℕ):ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
  rw [e2, e3, Real.rpow_natCast, Real.rpow_natCast]; ring

lemma sed_ode (r σ γ : ℝ) (hσ : 0 < σ) (hγ : γ * (γ - 1) = 2 * r / σ ^ 2) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (σ * x * (1 - x)) ^ 2 / 2 * sedChi1 γ x = r * sedPhi1 γ x := by
  rw [sedPhi1_eq γ hx0 hx1]
  unfold sedChi1
  rw [hγ]
  field_simp

lemma sed_wronsk (γ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sedPhi1 γ (1 - x) * sedPsi1 γ x + sedPsi1 γ (1 - x) * sedPhi1 γ x = 2 * γ - 1 := by
  have hx1' : (0:ℝ) < 1 - x := by linarith
  unfold sedPhi1 sedPsi1
  rw [show 1 - (1 - x) = x by ring]
  have a1 := sed_rp hx0 (1 - γ) (γ - 1) (by ring)
  have a2 := sed_rp hx1' γ (-γ) (by ring)
  have a3 := sed_rp hx0 (-γ) γ (by ring)
  have a4 := sed_rp hx1' (γ - 1) (1 - γ) (by ring)
  calc _ = (x ^ (1 - γ) * x ^ (γ - 1)) * ((1 - x) ^ γ * (1 - x) ^ (-γ)) * (γ - x)
        + (x ^ (-γ) * x ^ γ) * ((1 - x) ^ (γ - 1) * (1 - x) ^ (1 - γ)) * (γ - (1 - x)) := by ring
    _ = _ := by rw [a1, a2, a3, a4]; ring

theorem solution (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ δ ∈ Ioo a b, DifferentiableAt ℝ f δ ∧ DifferentiableAt ℝ (deriv f) δ) :
    (∀ δ ∈ Ioo a b, (σ * δ * (1 - δ)) ^ 2 / 2 * deriv (deriv f) δ - r * f δ = 0) ↔
      ∃ C₀ C₁ : ℝ, ∀ δ ∈ Ioo a b,
        f δ = SeqExpDiffusion.contValue (SeqExpDiffusion.gammaOf r σ) C₀ C₁ δ := by
  set γ := SeqExpDiffusion.gammaOf r σ with hγdef
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 8 * r / σ ^ 2 by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + 8 * r / σ ^ 2) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by have : 0 ≤ 8 * r / σ ^ 2 := by positivity
                                linarith)
  have hγ : γ * (γ - 1) = 2 * r / σ ^ 2 := by
    simp only [hγdef, SeqExpDiffusion.gammaOf]
    linear_combination hs / 4
  have hW : 0 < 2 * γ - 1 := by simp only [hγdef, SeqExpDiffusion.gammaOf]; linarith
  have hI : ∀ δ ∈ Ioo a b, 0 < δ ∧ δ < 1 :=
    fun δ hδ => ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hcv : ∀ C₀ C₁ δ, SeqExpDiffusion.contValue γ C₀ C₁ δ
      = C₀ * sedPhi1 γ (1 - δ) + C₁ * sedPhi1 γ δ := by
    intro C₀ C₁ δ
    unfold SeqExpDiffusion.contValue sedPhi1
    rw [show 1 - (1 - δ) = δ by ring]; ring
  have hphi0 : ∀ x, 0 < x → x < 1 →
      HasDerivAt (fun y => sedPhi1 γ (1 - y)) (-sedPsi1 γ (1 - x)) x := by
    intro x h0 h1
    have := (sedPhi1_hasDerivAt γ (x := 1 - x) (by linarith) (by linarith)).comp x
      ((hasDerivAt_id x).const_sub 1)
    exact this.congr_deriv (by simp)
  have hpsi0 : ∀ x, 0 < x → x < 1 →
      HasDerivAt (fun y => -sedPsi1 γ (1 - y)) (sedChi1 γ (1 - x)) x := by
    intro x h0 h1
    have := ((sedPsi1_hasDerivAt γ (x := 1 - x) (by linarith) (by linarith)).comp x
      ((hasDerivAt_id x).const_sub 1)).neg
    exact this.congr_deriv (by simp)
  have hode0 : ∀ δ, 0 < δ → δ < 1 →
      (σ * δ * (1 - δ)) ^ 2 / 2 * sedChi1 γ (1 - δ) = r * sedPhi1 γ (1 - δ) := by
    intro δ h0 h1
    have e := sed_ode r σ γ hσ hγ (x := 1 - δ) (by linarith) (by linarith)
    rw [show σ * (1 - δ) * (1 - (1 - δ)) = σ * δ * (1 - δ) by ring] at e
    exact e
  constructor
  · intro hode
    have hf1 : ∀ δ ∈ Ioo a b, HasDerivAt f (deriv f δ) δ := fun δ h => (hf δ h).1.hasDerivAt
    have hf2 : ∀ δ ∈ Ioo a b, HasDerivAt (deriv f) (deriv (deriv f) δ) δ :=
      fun δ h => (hf δ h).2.hasDerivAt
    have key : ∀ δ ∈ Ioo a b, (σ * δ * (1 - δ)) ^ 2 / 2 * deriv (deriv f) δ = r * f δ :=
      fun δ h => by linarith [hode δ h]
    set K₁ : ℝ → ℝ := fun δ => f δ * sedPsi1 γ δ - deriv f δ * sedPhi1 γ δ with hK₁
    set K₀ : ℝ → ℝ := fun δ => f δ * (-sedPsi1 γ (1 - δ)) - deriv f δ * sedPhi1 γ (1 - δ)
      with hK₀
    have hpos : ∀ δ, 0 < δ → δ < 1 → (σ * δ * (1 - δ)) ^ 2 / 2 ≠ 0 := by
      intro δ h0 h1
      have : 0 < σ * δ * (1 - δ) := mul_pos (mul_pos hσ h0) (by linarith)
      positivity
    have hK1 : ∀ δ ∈ Ioo a b, HasDerivAt K₁ 0 δ := by
      intro δ h; obtain ⟨h0, h1⟩ := hI δ h
      have := ((hf1 δ h).mul (sedPsi1_hasDerivAt γ h0 h1)).sub
        ((hf2 δ h).mul (sedPhi1_hasDerivAt γ h0 h1))
      refine this.congr_deriv ?_
      apply mul_left_cancel₀ (hpos δ h0 h1)
      linear_combination (f δ) * sed_ode r σ γ hσ hγ h0 h1 - (sedPhi1 γ δ) * key δ h
    have hK0 : ∀ δ ∈ Ioo a b, HasDerivAt K₀ 0 δ := by
      intro δ h; obtain ⟨h0, h1⟩ := hI δ h
      have := ((hf1 δ h).mul (hpsi0 δ h0 h1)).sub ((hf2 δ h).mul (hphi0 δ h0 h1))
      refine this.congr_deriv ?_
      apply mul_left_cancel₀ (hpos δ h0 h1)
      linear_combination (f δ) * hode0 δ h0 h1 - (sedPhi1 γ (1 - δ)) * key δ h
    have hconst : ∀ (K : ℝ → ℝ), (∀ δ ∈ Ioo a b, HasDerivAt K 0 δ) →
        ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, K x = K y := by
      intro K hK x hx y hy
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hK z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hK z hz).deriv) hx hy
    have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨K₁ ((a + b) / 2) / (2 * γ - 1), -K₀ ((a + b) / 2) / (2 * γ - 1), ?_⟩
    intro δ h
    obtain ⟨h0, h1⟩ := hI δ h
    rw [hcv, ← hconst K₁ hK1 δ h _ hc, ← hconst K₀ hK0 δ h _ hc]
    have hw := sed_wronsk γ h0 h1
    field_simp
    simp only [hK₁, hK₀]
    linear_combination (-(f δ)) * hw
  · rintro ⟨C₀, C₁, hC⟩ δ hδ
    obtain ⟨h0, h1⟩ := hI δ hδ
    have hg : ∀ y ∈ Ioo a b,
        HasDerivAt f (C₀ * (-sedPsi1 γ (1 - y)) + C₁ * sedPsi1 γ y) y := by
      intro y hy
      obtain ⟨y0, y1⟩ := hI y hy
      have := ((hphi0 y y0 y1).const_mul C₀).add ((sedPhi1_hasDerivAt γ y0 y1).const_mul C₁)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [hC z hz, hcv]
      rfl
    have hd : deriv f =ᶠ[nhds δ] fun y => C₀ * (-sedPsi1 γ (1 - y)) + C₁ * sedPsi1 γ y := by
      filter_upwards [Ioo_mem_nhds hδ.1 hδ.2] with z hz
      exact (hg z hz).deriv
    have h2 := ((hpsi0 δ h0 h1).const_mul C₀).add ((sedPsi1_hasDerivAt γ h0 h1).const_mul C₁)
    rw [(h2.congr_of_eventuallyEq hd).deriv, hC δ hδ, hcv]
    linear_combination C₀ * hode0 δ h0 h1 + C₁ * sed_ode r σ γ hσ hγ h0 h1
