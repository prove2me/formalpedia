-- Prove2me | solution 1 for SwitchbackFLD.three_threshold_taylor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:33:11.89242+00:00
-- url     : https://prove2.me/submissions/fdca1404-cc7e-43e2-b4f2-63fe1762bf23

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD Set

private theorem remainder (f : ℝ → ℝ) (p r A ρ : ℝ) (hA : 0 ≤ A) (hr : A < r) (hρ : 0 ≤ ρ)
    (hf : DifferentiableOn ℝ f (Ioo (p-r) (p+r))) (hf' : DifferentiableOn ℝ (deriv f) (Ioo (p-r) (p+r)))
    (hb : ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv f) x| ≤ ρ) (x : ℝ) (hx : |x-p| ≤ A) :
    |f x - (f p + deriv f p*(x-p))| ≤ ρ*A^2 := by
  let I := Icc (p-A) (p+A)
  have sub : I ⊆ Ioo (p-r) (p+r) := fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have diff (y) (hy : y ∈ I) := hf.differentiableAt (isOpen_Ioo.mem_nhds (sub hy))
  have diff' (y) (hy : y ∈ I) := hf'.differentiableAt (isOpen_Ioo.mem_nhds (sub hy))
  have hp : p ∈ I := ⟨by linarith,by linarith⟩
  have lip (y : ℝ) (hy : y ∈ I) : |deriv f y - deriv f p| ≤ ρ*A := by
    have h := (convex_Icc (p-A) (p+A)).norm_image_sub_le_of_norm_deriv_le diff'
      (fun z hz => by simpa only [Real.norm_eq_abs] using hb z (sub hz)) hp hy
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩) hρ)
  let g := fun y => f y - deriv f p*(y-p)
  have dg (y) (hy : y ∈ I) : HasDerivAt g (deriv f y-deriv f p) y := by
    simpa [g,Pi.sub_apply] using! (diff y hy).hasDerivAt.sub (((hasDerivAt_id y).sub_const p).const_mul (deriv f p))
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h := (convex_Icc (p-A) (p+A)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (dg y hy).differentiableAt) (fun y hy => by rw [(dg y hy).deriv]; exact lip y hy)
    hp (show x ∈ I from ⟨by linarith,by linarith⟩)
  calc
    _ = |g x-g p| := by congr 1; dsimp [g];ring
    _ ≤ ρ*A*|x-p| := h
    _ ≤ ρ*A*A := mul_le_mul_of_nonneg_left hx (mul_nonneg hρ hA)
    _ = _ := by ring

theorem solution (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (p e a B r ρ : ℝ)
    (he : 0 < e) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr : B*e < r)
    (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f (Ioo (p-r) (p+r)))
    (hf' : DifferentiableOn ℝ (deriv f) (Ioo (p-r) (p+r)))
    (hb : ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv f) x| ≤ ρ)
    (hz : |a*(q 1+2*q 2)| ≤ B ∧ |a*q 2-1| ≤ B ∧ 2 ≤ B) :
    |threeCombo q e (f (p+(a*(q 1+2*q 2))*e)) (f (p+(a*q 2-1)*e)) (f (p-2*e))
      - deriv f p| ≤ (2+4*(q 2/q 1))*ρ*B^2*e := by
  let z : Fin 3 → ℝ := ![a*(q 1+2*q 2),a*q 2-1,-2]
  let R (i : Fin 3) := f (p+z i*e) - (f p+deriv f p*(z i*e))
  let A := ρ*(B*e)^2
  have hR (i : Fin 3) : |R i| ≤ A := by
    have hi : |z i| ≤ B := by fin_cases i; exact hz.1; exact hz.2.1; simpa [z] using hz.2.2
    have hh := remainder f p r (B*e) ρ (mul_nonneg hB he.le) hr hρ hf hf' hb (p+z i*e)
      (by simpa [abs_mul,abs_of_pos he] using mul_le_mul_of_nonneg_right hi he.le)
    simpa [R,A] using hh
  let k := q 2/q 1
  have hk : 0 ≤ k := div_nonneg (hq _).le (hq _).le
  have algebra : threeCombo q e (f (p+(a*(q 1+2*q 2))*e)) (f (p+(a*q 2-1)*e)) (f (p-2*e))
      - deriv f p = ((1+2*k)*R 1 - k*R 0 - (1+k)*R 2)/e := by
    dsimp [threeCombo,k,R,z]
    rw [show p+ -2*e = p-2*e by ring]
    field_simp [he.ne',(hq 1).ne'];ring
  rw [algebra,abs_div,abs_of_pos he, div_le_iff₀ he]
  obtain ⟨h₀,h₀'⟩ := abs_le.mp (hR 0)
  obtain ⟨h₁,h₁'⟩ := abs_le.mp (hR 1)
  obtain ⟨h₂,h₂'⟩ := abs_le.mp (hR 2)
  change _ ≤ (2+4*k)*ρ*B^2*e*e
  have eq : (2+4*k)*ρ*B^2*e*e = (2+4*k)*A := by dsimp [A];ring
  rw [eq]
  apply abs_le.mpr; constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+2*k),
      mul_le_mul_of_nonneg_left h₀' hk,mul_le_mul_of_nonneg_left h₂' (by positivity : 0 ≤ 1+k)]
  · linarith [mul_le_mul_of_nonneg_left h₁' (by positivity : 0 ≤ 1+2*k),
      mul_le_mul_of_nonneg_left h₀ hk,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+k)]
