-- Prove2me | solution 1 for CalibMechDesign.finitePosteriorEnergy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:41:21.296899+00:00
-- url     : https://prove2.me/submissions/cace3c90-8eef-4ca2-b211-8b7636b5ca20

import Mathlib
open Finset Classical

theorem solution {X H : Type*} [Fintype X] [Fintype H] (w : X → ℝ) (hw : w ∈ stdSimplex ℝ X)
    (π : X → H) (p : X → ℝ) (q : H → ℝ) (m : H → ℝ)
    (hm : ∀ h, ∑ x, (if π x = h then w x else 0) = m h)
    (hb : ∀ h, ∑ x, (if π x = h then w x*p x else 0) = m h*q h) :
    let Δ := (∑ x, w x*(p x)^2) - ∑ h, m h*(q h)^2
    (∑ x, w x*(p x-q (π x))^2) = Δ ∧ 0 ≤ Δ ∧
      ∀ (Y : X → ℝ), (∀ x, |Y x| ≤ 1) → ∀ δ : ℝ, 0 < δ →
        (2*δ)*(∑ h, |∑ x, if π x = h then w x*(p x-q h)*Y x else 0|) ≤ Δ+δ^2 := by
  classical
  intro Δ
  have fiber (F : H → ℝ) (G : X → ℝ) : (∑ x, G x*F (π x)) =
      ∑ h, (∑ x, if π x = h then G x else 0) * F h := by
    simp only [sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
  have hv : (∑ x, w x * (p x - q (π x)) ^ 2) = Δ := by
    have e (x) : w x*(p x-q (π x))^2 =
        w x*(p x)^2 - 2*((w x*p x)*q (π x)) + w x*(q (π x))^2 := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [fiber q (fun x => w x * p x),fiber (fun h => (q h)^2) w]
    simp only [hb,hm,mul_assoc,← sq]; dsimp [Δ]; ring
  refine ⟨hv,hv ▸ sum_nonneg (fun x _ => mul_nonneg (hw.1 x) (sq_nonneg _)),?_⟩
  intro Y hY δ hδ
  have hu (h) : |∑ x, if π x = h then w x*(p x-q h)*Y x else 0| ≤
      ∑ x, if π x = h then w x*|p x-q h| else 0 := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro x _; split_ifs
    · rw [abs_mul,abs_mul,abs_of_nonneg (hw.1 x)]
      exact mul_le_of_le_one_right (mul_nonneg (hw.1 x) (abs_nonneg _)) (hY x)
    · simp
  have h1 := sum_le_sum (s := univ) (fun h _ => hu h)
  conv_rhs at h1 => rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_sum,← hv]
  have hs (x) : 2*δ*(w x*|p x-q (π x)|) ≤ w x*(p x-q (π x))^2 + w x*δ^2 := by
    have he := mul_nonneg (hw.1 x) (sq_nonneg (|p x-q (π x)|-δ))
    rw [sub_sq,sq_abs] at he; linarith
  simpa only [sum_add_distrib,← sum_mul,hw.2,one_mul] using sum_le_sum (s := univ) (fun x _ => hs x)
