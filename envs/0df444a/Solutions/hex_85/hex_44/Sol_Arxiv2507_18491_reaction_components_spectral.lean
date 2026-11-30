-- Prove2me | solution 1 for Arxiv2507_18491.reaction_components_spectral
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:15:56.430434+00:00
-- url     : https://prove2.me/submissions/34f8fac0-d521-486d-b4d3-c0c1a75214c5

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_spectral
open Arxiv2507_18491

lemma hd_exp (A c : ℂ) (f : ℝ → ℂ) (hf : ∀ w : ℝ, f w = Complex.exp (A + c * (w : ℂ))) (x : ℝ) :
    HasDerivAt f (c * f x) x := by
  have hfe : f = fun w : ℝ => Complex.exp (A + c * (w : ℂ)) := funext hf
  subst hfe
  have h1 : HasDerivAt (fun w : ℝ => A + c * (w : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp.const_mul c).const_add A
  have h2 := h1.cexp
  convert h2 using 1
  ring

/-- Derivative of the exponentials `Zfun` in the source height `z'`. -/
lemma hasDerivAt_Zfun_src (k : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (krho z z' : ℝ) :
    HasDerivAt (fun w => Zfun k d l l' a b krho z w)
      ((sgnS l' l' b : ℂ) * (Complex.I * vkz (k l') krho) * Zfun k d l l' a b krho z z') z' := by
  set kz := vkz (k l) krho
  set kz' := vkz (k l') krho
  cases a <;> cases b
  · -- false false
    by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (kz * Arxiv2507_18491.refl d (l - 1) z - kz' * (2 * d l')))
        (Complex.I * kz') (fun w => Zfun k d l l' false false krho z w) (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (- kz * z))
        (Complex.I * kz') (fun w => Zfun k d l l' false false krho z w) (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z'
      simpa [sgnS] using this
  · -- false true
    by_cases h : l < l'
    · have := hd_exp (Complex.I * (kz * Arxiv2507_18491.refl d (l - 1) z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' false true krho z w) (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (kz' * (2 * d (l' - 1)) - kz * z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' false true krho z w) (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
  · -- true false
    by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (kz * z - kz' * (2 * d l')))
        (Complex.I * kz') (fun w => Zfun k d l l' true false krho z w) (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (- kz * Arxiv2507_18491.refl d l z))
        (Complex.I * kz') (fun w => Zfun k d l l' true false krho z w) (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z'
      simpa [sgnS] using this
  · -- true true
    by_cases h : l < l'
    · have := hd_exp (Complex.I * (kz * z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' true true krho z w) (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z'
      simpa [sgnS] using this
    · have := hd_exp (Complex.I * (kz' * (2 * d (l' - 1)) - kz * Arxiv2507_18491.refl d l z))
        (-(Complex.I * kz')) (fun w => Zfun k d l l' true true krho z w) (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z'
      simpa [sgnS] using this


/-- Derivative of the exponentials `Zfun` in the target height `z`. -/
lemma hasDerivAt_Zfun_tgt (k : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (a b : Dir) (krho z z' : ℝ) :
    HasDerivAt (fun w => Zfun k d l l' a b krho w z')
      ((if a then (1 : ℂ) else -1) * (Complex.I * vkz (k l) krho) *
        Zfun k d l l' a b krho z z') z := by
  set kz := vkz (k l) krho
  set kz' := vkz (k l') krho
  cases a <;> cases b
  · by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (kz * (2 * d (l - 1)) - kz' * Arxiv2507_18491.refl d l' z'))
        (-(Complex.I * kz)) (fun w => Zfun k d l l' false false krho w z') (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z
      simpa using this
    · have := hd_exp (Complex.I * (kz' * z'))
        (-(Complex.I * kz)) (fun w => Zfun k d l l' false false krho w z') (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z
      simpa using this
  · by_cases h : l < l'
    · have := hd_exp (Complex.I * (kz * (2 * d (l - 1)) - kz' * z'))
        (-(Complex.I * kz)) (fun w => Zfun k d l l' false true krho w z') (by
          intro w; simp only [Zfun, h, if_true, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z
      simpa using this
    · have := hd_exp (Complex.I * (kz' * Arxiv2507_18491.refl d (l' - 1) z'))
        (-(Complex.I * kz)) (fun w => Zfun k d l l' false true krho w z') (by
          intro w; simp only [Zfun, h, if_false]; congr 1; ring) z
      simpa using this
  · by_cases h : l ≤ l'
    · have := hd_exp (Complex.I * (- kz' * Arxiv2507_18491.refl d l' z'))
        (Complex.I * kz) (fun w => Zfun k d l l' true false krho w z') (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z
      simpa using this
    · have := hd_exp (Complex.I * (kz' * z' - kz * (2 * d l)))
        (Complex.I * kz) (fun w => Zfun k d l l' true false krho w z') (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z
      simpa using this
  · by_cases h : l < l'
    · have := hd_exp (Complex.I * (- kz' * z'))
        (Complex.I * kz) (fun w => Zfun k d l l' true true krho w z') (by
          intro w; simp only [Zfun, h, if_true]; congr 1; ring) z
      simpa using this
    · have := hd_exp (Complex.I * (kz' * Arxiv2507_18491.refl d (l' - 1) z' - kz * (2 * d l)))
        (Complex.I * kz) (fun w => Zfun k d l l' true true krho w z') (by
          intro w; simp only [Zfun, h, if_false, Arxiv2507_18491.refl]; congr 1; push_cast; ring) z
      simpa using this

section
variable (omega : ℝ) (K muL : ℕ → ℝ) (d : ℕ → ℝ) (l l' : ℕ) (psiD : Dir → Dir → ℝ → ℂ)
  (krho : ℝ)

lemma psiReac_src (z z' : ℝ) :
    HasDerivAt (fun w => psiReac omega K muL d l l' psiD krho z w)
      (-(2 * (omega : ℂ) * (muL l' : ℂ) * vkz (K l') krho)⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * vkz (K l') krho) * Zfun K d l l' a b krho z z')) z' := by
  unfold psiReac
  apply HasDerivAt.const_mul
  simp only [Fintype.sum_bool]
  refine HasDerivAt.add (HasDerivAt.add ?_ ?_) (HasDerivAt.add ?_ ?_) <;>
    exact (hasDerivAt_Zfun_src K d l l' _ _ krho z z').const_mul _

lemma psiReac_tgt (z z' : ℝ) :
    HasDerivAt (fun w => psiReac omega K muL d l l' psiD krho w z')
      (-(2 * (omega : ℂ) * (muL l' : ℂ) * vkz (K l') krho)⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((if a then (1 : ℂ) else -1) * (Complex.I * vkz (K l) krho) *
            Zfun K d l l' a b krho z z')) z := by
  unfold psiReac
  apply HasDerivAt.const_mul
  simp only [Fintype.sum_bool]
  refine HasDerivAt.add (HasDerivAt.add ?_ ?_) (HasDerivAt.add ?_ ?_) <;>
    exact (hasDerivAt_Zfun_tgt K d l l' _ _ krho z z').const_mul _

/-- Closed form of `ψ̃ = -∂_{z'} ψ`. -/
lemma psiT_eq :
    (fun z₁ z₂ => -deriv (fun w => psiReac omega K muL d l l' psiD krho z₁ w) z₂) =
      fun z₁ z₂ => (2 * (omega : ℂ) * (muL l' : ℂ) * vkz (K l') krho)⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * vkz (K l') krho) * Zfun K d l l' a b krho z₁ z₂) := by
  funext z₁ z₂
  rw [(psiReac_src omega K muL d l l' psiD krho z₁ z₂).deriv]
  ring

lemma psiT_tgt (z z' : ℝ) :
    HasDerivAt (fun w => (2 * (omega : ℂ) * (muL l' : ℂ) * vkz (K l') krho)⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * vkz (K l') krho) * Zfun K d l l' a b krho w z'))
      ((2 * (omega : ℂ) * (muL l' : ℂ) * vkz (K l') krho)⁻¹ *
        ∑ a : Dir, ∑ b : Dir, psiD a b krho *
          ((sgnS l' l' b : ℂ) * (Complex.I * vkz (K l') krho) *
            ((if a then (1 : ℂ) else -1) * (Complex.I * vkz (K l) krho) *
              Zfun K d l l' a b krho z z'))) z := by
  apply HasDerivAt.const_mul
  simp only [Fintype.sum_bool]
  refine HasDerivAt.add (HasDerivAt.add ?_ ?_) (HasDerivAt.add ?_ ?_) <;>
    exact ((hasDerivAt_Zfun_tgt K d l l' _ _ krho z z').const_mul _).const_mul _

end

end Sol_FMM_spectral

open Arxiv2507_18491 Sol_FMM_spectral in
theorem solution (omega : ℝ) (epsL muL : ℕ → ℝ) (homega : 0 < omega)
    (heps : ∀ j, 0 < epsL j) (hmu : ∀ j, 0 < muL j) (L : ℕ) (d : ℕ → ℝ)
    (hd : IsInterfaces L d) (l l' : ℕ) (kx ky : ℝ) (hk0 : 0 < krhoOf kx ky)
    (hkz : vkz (waveNum omega epsL muL l') (krhoOf kx ky) ≠ 0)
    (phiD psiD : Dir → Dir → ℝ → ℂ) (z z' : ℝ)
    (hz : InLayer L d l z) (hz' : InLayer L d l' z') :
    specGE omega (waveNum omega epsL muL l) (muL l) kx ky
        (phiReac omega (waveNum omega epsL muL) d l l' phiD (krhoOf kx ky))
        (psiReac omega (waveNum omega epsL muL) muL d l l' psiD (krhoOf kx ky))
        (fun z₁ z₂ => -deriv (fun w =>
          psiReac omega (waveNum omega epsL muL) muL d l l' psiD (krhoOf kx ky) z₁ w) z₂)
        z z' =
      ∑ a : Dir, ∑ b : Dir,
        GhatReac (waveNum omega epsL muL) muL d l l' a b (phiD a b) (psiD a b) kx ky z z' := by
  set K := waveNum omega epsL muL
  have hKl : (K l : ℂ) ≠ 0 := by
    have : 0 < K l := mul_pos homega (Real.sqrt_pos.2 (mul_pos (heps l) (hmu l)))
    exact_mod_cast this.ne'
  have hw : (omega : ℂ) ≠ 0 := by exact_mod_cast homega.ne'
  have hm : (muL l' : ℂ) ≠ 0 := by exact_mod_cast (hmu l').ne'
  have hr2 : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < kx ^ 2 + ky ^ 2 := by
      have := hk0; unfold krhoOf at this; exact Real.sqrt_pos.1 this
    exact_mod_cast this.ne'
  rw [psiT_eq]
  unfold specGE
  simp only []
  rw [(psiReac_tgt omega K muL d l l' psiD (krhoOf kx ky) z z').deriv,
    (psiT_tgt omega K muL d l l' psiD (krhoOf kx ky) z z').deriv]
  simp only [phiReac, psiReac, GhatReac, Theta, gam, Fintype.sum_bool]
  have hs1 : sgnS l' l' true = -1 := by simp [sgnS]
  have hs2 : sgnS l' l' false = 1 := by simp [sgnS]
  simp only [hs1, hs2, if_true, if_false, Bool.false_eq_true]
  generalize vkz (K l) (krhoOf kx ky) = kz at *
  generalize vkz (K l') (krhoOf kx ky) = kz' at *
  generalize ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) = kr2 at *
  match_scalars
  all_goals field_simp
  all_goals first | ring1 | (simp only [Complex.I_sq]; ring1) | (ring_nf; simp only [Complex.I_sq]; ring1)
