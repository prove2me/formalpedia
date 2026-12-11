-- Prove2me | solution 1 for FiniteEnergyPlane.false_of_circleLoops_concentrate
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T20:33:26.242107+00:00
-- url     : https://prove2.me/submissions/c29580f3-fbb3-4ab4-9cf9-b7ad1a3cce7e

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib



/-! Child T of P fb9b3dbb: circle loops cannot concentrate a full turn on a shrinking arc. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology


theorem gbpt_conj_mul (m : ℂ) (hm : ‖m‖ = 1) : (starRingEnd ℂ) m * m = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hm]; norm_num

theorem gbpt_normSq {w : ℂ} {r : ℝ} (hw : ‖w‖ = r) : w.re * w.re + w.im * w.im = r ^ 2 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]

theorem gbpt_eq_of_re_pos {z m : ℂ} (hz : ‖z‖ = 1) (hm : ‖m‖ = 1)
    (hre : 0 < (z * (starRingEnd ℂ) m).re) (him : (z * (starRingEnd ℂ) m).im = 0) : z = m := by
  have hn : ‖z * (starRingEnd ℂ) m‖ = 1 := by rw [norm_mul, Complex.norm_conj, hz, hm, one_mul]
  have h2 := gbpt_normSq hn
  rw [him, mul_zero, add_zero] at h2
  have hre1 : (z * (starRingEnd ℂ) m).re = 1 := by nlinarith
  have hw : z * (starRingEnd ℂ) m = 1 := Complex.ext (by simp [hre1]) (by simp [him])
  calc z = z * ((starRingEnd ℂ) m * m) := by rw [gbpt_conj_mul m hm, mul_one]
    _ = (z * (starRingEnd ℂ) m) * m := by ring
    _ = m := by rw [hw, one_mul]

theorem gbpt_eq_of_im_eq {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (hr : 0 < w.re)
    (hr' : 0 < w'.re) (hi : w.im = w'.im) : w = w' := by
  have h1 := gbpt_normSq hw
  have h2 := gbpt_normSq hw'
  have hp : (w.re - w'.re) * (w.re + w'.re) = 0 := by
    rw [hi] at h1; linear_combination h1 - h2
  rcases mul_eq_zero.1 hp with h | h
  · exact Complex.ext (by linarith) hi
  · linarith

theorem gbpt_int_cases (N : ℤ) : (N : ℝ) ≤ -1 ∨ (N : ℝ) = 0 ∨ 1 ≤ (N : ℝ) := by
  rcases lt_trichotomy N 0 with h | h | h
  · left; exact_mod_cast (show N ≤ -1 by omega)
  · right; left; simp [h]
  · right; right; exact_mod_cast (show 1 ≤ N by omega)

/-- Exact hitting of a value of a locally injective circle-valued map by uniformly close maps. -/
theorem gbpt_hit (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1) (x₀ : ℝ)
    (hinj : ∃ ε > 0, InjOn g (ball x₀ ε)) :
    ∃ x₁ x₂ η : ℝ, x₁ ≤ x₂ ∧ 0 < η ∧ ∀ F : ℝ → ℂ, ContinuousOn F (Icc x₁ x₂) →
      (∀ x, ‖F x‖ = 1) → (∀ x ∈ Icc x₁ x₂, ‖F x - g x‖ < η) → ∃ x ∈ Icc x₁ x₂, F x = g x₀ := by
  obtain ⟨ε, hε, hinj⟩ := hinj
  set m := g x₀ with hmdef
  have hm : ‖m‖ = 1 := hg1 x₀
  set A : ℝ → ℂ := fun x => g x * (starRingEnd ℂ) m with hA
  have hAc : Continuous A := hg.mul continuous_const
  have hA0 : A x₀ = 1 := by simp only [hA]; rw [← hmdef, mul_comm, gbpt_conj_mul m hm]
  have hAn : ∀ x, ‖A x‖ = 1 := fun x => by
    simp only [hA]; rw [norm_mul, Complex.norm_conj, hg1, hm, one_mul]
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hAc x₀ (1 / 2) (by norm_num)
  set ε' := min (δ / 2) (ε / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hsub : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), dist x x₀ < δ ∧ x ∈ ball x₀ ε := by
    intro x hx
    have h1 : |x - x₀| ≤ ε' := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq]; linarith [min_le_left (δ / 2) (ε / 2)]
    · rw [mem_ball, Real.dist_eq]; linarith [min_le_right (δ / 2) (ε / 2)]
  have hAre : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), 1 / 2 < (A x).re := by
    intro x hx
    have h := hcont x (hsub x hx).1
    rw [hA0, dist_eq_norm] at h
    have h3 := lt_of_le_of_lt (Complex.abs_re_le_norm (A x - 1)) h
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith [(abs_lt.1 h3).1]
  set h : ℝ → ℝ := fun x => (A x).im with hh
  have hhc : Continuous h := Complex.continuous_im.comp hAc
  have hinjI : InjOn h (Icc (x₀ - ε') (x₀ + ε')) := by
    intro x hx y hy hxy
    have hAxy : A x = A y := gbpt_eq_of_im_eq (hAn x) (hAn y) (by linarith [hAre x hx])
      (by linarith [hAre y hy]) hxy
    have hgxy : g x = g y := by
      have := congrArg (· * m) hAxy
      simp only [hA, mul_assoc, gbpt_conj_mul m hm, mul_one] at this
      exact this
    exact hinj (hsub x hx).2 (hsub y hy).2 hgxy
  have hx12 : x₀ - ε' ≤ x₀ + ε' := by linarith
  have hx0I : x₀ ∈ Icc (x₀ - ε') (x₀ + ε') := ⟨by linarith, by linarith⟩
  have hl : x₀ - ε' ∈ Icc (x₀ - ε') (x₀ + ε') := left_mem_Icc.2 hx12
  have hr : x₀ + ε' ∈ Icc (x₀ - ε') (x₀ + ε') := right_mem_Icc.2 hx12
  have hh0 : h x₀ = 0 := by simp [hh, hA0]
  have hsign : (h (x₀ - ε') < 0 ∧ 0 < h (x₀ + ε')) ∨ (0 < h (x₀ - ε') ∧ h (x₀ + ε') < 0) := by
    rcases le_total (h (x₀ - ε')) (h (x₀ + ε')) with hle | hle
    · have hm' := ContinuousOn.strictMonoOn_of_injOn_Icc hx12 hle hhc.continuousOn hinjI
      have a1 := hm' hl hx0I (by linarith)
      have a2 := hm' hx0I hr (by linarith)
      rw [hh0] at a1 a2
      exact Or.inl ⟨a1, a2⟩
    · have hm' := ContinuousOn.strictMonoOn_of_injOn_Icc (f := fun x => -h x) hx12 (neg_le_neg hle)
        hhc.neg.continuousOn (fun x hx y hy hxy => hinjI hx hy (by simpa using hxy))
      have a1 := hm' hl hx0I (by linarith)
      have a2 := hm' hx0I hr (by linarith)
      simp only [hh0] at a1 a2
      exact Or.inr ⟨by linarith, by linarith⟩
  set η := min (min |h (x₀ - ε')| |h (x₀ + ε')|) (1 / 2) with hη
  have hη0 : 0 < η := by
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · exact lt_min (lt_min (abs_pos.2 a.ne) (abs_pos.2 b.ne')) (by norm_num)
    · exact lt_min (lt_min (abs_pos.2 a.ne') (abs_pos.2 b.ne)) (by norm_num)
  refine ⟨x₀ - ε', x₀ + ε', η, hx12, hη0, fun F hF hF1 hclose => ?_⟩
  set B : ℝ → ℂ := fun x => F x * (starRingEnd ℂ) m with hB
  have hBc : ContinuousOn (fun x => (B x).im) (Icc (x₀ - ε') (x₀ + ε')) :=
    Complex.continuous_im.comp_continuousOn (hF.mul continuousOn_const)
  have hBA : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), ‖B x - A x‖ < η := fun x hx => by
    have : B x - A x = (F x - g x) * (starRingEnd ℂ) m := by simp only [hB, hA]; ring
    rw [this, norm_mul, Complex.norm_conj, hm, mul_one]; exact hclose x hx
  have him : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), |(B x).im - h x| < η := fun x hx => by
    have := Complex.abs_im_le_norm (B x - A x)
    rw [Complex.sub_im] at this
    exact lt_of_le_of_lt this (hBA x hx)
  have hre : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), 0 < (B x).re := fun x hx => by
    have := Complex.abs_re_le_norm (B x - A x)
    rw [Complex.sub_re] at this
    have h1 := lt_of_le_of_lt this (hBA x hx)
    have h2 := hAre x hx
    have h3 : η ≤ 1 / 2 := min_le_right _ _
    linarith [(abs_lt.1 h1).1]
  have h0 : (0 : ℝ) ∈ uIcc ((B (x₀ - ε')).im) ((B (x₀ + ε')).im) := by
    have e1 := him _ hl
    have e2 := him _ hr
    have m1 : η ≤ |h (x₀ - ε')| := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : η ≤ |h (x₀ + ε')| := (min_le_left _ _).trans (min_le_right _ _)
    rw [mem_uIcc]
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_neg a] at m1; rw [abs_of_pos b] at m2
      left; constructor <;> linarith [(abs_lt.1 e1).2, (abs_lt.1 e2).1]
    · rw [abs_of_pos a] at m1; rw [abs_of_neg b] at m2
      right; constructor <;> linarith [(abs_lt.1 e1).1, (abs_lt.1 e2).2]
  have hI : uIcc (x₀ - ε') (x₀ + ε') = Icc (x₀ - ε') (x₀ + ε') := uIcc_of_le hx12
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (f := fun x => (B x).im) (a := x₀ - ε')
    (b := x₀ + ε') (by rw [hI]; exact hBc) h0
  rw [hI] at hx
  exact ⟨x, hx, gbpt_eq_of_re_pos (hF1 x) hm (hre x hx) hx0⟩

/-- A path on the circle from `q` to `q'` meets the image of every map uniformly close to `g`. -/
theorem gbpt_key (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgl : ∀ x, ∃ ε > 0, InjOn g (ball x ε)) (y₀ : ℂ)
    (hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ y₀ → ∃ x, g x = y) (q q' : ℂ) (hq : ‖q‖ = 1)
    (hq' : ‖q'‖ = 1) (hne : q ≠ q') :
    ∃ L η : ℝ, 0 < η ∧ ∀ F : ℝ → ℂ, ContinuousOn F (Icc (-L) L) → (∀ x, ‖F x‖ = 1) →
      (∀ x ∈ Icc (-L) L, ‖F x - g x‖ < η) → ∀ (Γ : ℝ → ℂ) (P Q : ℝ), P ≤ Q →
      ContinuousOn Γ (Icc P Q) → (∀ s, ‖Γ s‖ = 1) → Γ P = q → Γ Q = q' →
      ∃ s ∈ Icc P Q, ∃ x ∈ Icc (-L) L, Γ s = F x := by
  set d := q - q' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  set ℓ : ℂ → ℝ := fun z => (z * (starRingEnd ℂ) d).re with hℓ
  set ρ := (q * (starRingEnd ℂ) q').re with hρ
  have hn : ‖q * (starRingEnd ℂ) q'‖ = 1 := by rw [norm_mul, Complex.norm_conj, hq, hq', one_mul]
  have hρ1 : ρ < 1 := by
    have hle : ρ ≤ 1 := by
      have := Complex.re_le_norm (q * (starRingEnd ℂ) q')
      rw [hn] at this; exact this
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      have h2 := gbpt_normSq hn
      rw [← hρ, h] at h2
      have him : (q * (starRingEnd ℂ) q').im = 0 := by nlinarith
      exact gbpt_eq_of_re_pos hq hq' (by rw [← hρ, h]; norm_num) him
  have e1 : (q * (starRingEnd ℂ) q).re = 1 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hq]; norm_num
  have e2 : (q' * (starRingEnd ℂ) q').re = 1 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hq']; norm_num
  have e3 : (q' * (starRingEnd ℂ) q).re = ρ := by
    rw [hρ, ← Complex.conj_re (q * (starRingEnd ℂ) q')]; simp [mul_comm]
  have hℓq : ℓ q = 1 - ρ := by
    simp only [hℓ, hd, map_sub, mul_sub, Complex.sub_re, e1]
    rfl
  have hℓq' : ℓ q' = ρ - 1 := by
    simp only [hℓ, hd, map_sub, mul_sub, Complex.sub_re, e2, e3]
  set δ := 1 - ρ with hδ
  have hδ0 : 0 < δ := by linarith
  set c : ℝ := if ℓ y₀ = 0 then δ / 2 else 0 with hc
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> linarith
  have hcδ : c < δ := by rw [hc]; split_ifs <;> linarith
  have hcy : ℓ y₀ ≠ c := by
    rw [hc]; split_ifs with h
    · rw [h]; exact ne_of_lt (by linarith)
    · exact h
  set s0 := Real.sqrt (‖d‖ ^ 2 - c ^ 2) with hs0
  set mp : ℂ := (⟨c, s0⟩ : ℂ) * d / ((‖d‖ ^ 2 : ℝ) : ℂ) with hmp
  set mm : ℂ := (⟨c, -s0⟩ : ℂ) * d / ((‖d‖ ^ 2 : ℝ) : ℂ) with hmm
  have hd2 : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (norm_pos_iff.2 hd0) 2).ne'
  have hZ : ∀ z : ℂ, ‖z‖ = 1 → ℓ z = c → z = mp ∨ z = mm := by
    intro z hz hzc
    set w := z * (starRingEnd ℂ) d with hw
    have hwn : ‖w‖ = ‖d‖ := by rw [hw, norm_mul, Complex.norm_conj, hz, one_mul]
    have h2 := gbpt_normSq hwn
    have hwre : w.re = c := hzc
    have hsq : w.im ^ 2 = s0 ^ 2 := by
      rw [hwre] at h2
      rw [hs0, Real.sq_sqrt (by nlinarith)]; nlinarith
    have hzw : z = w * d / ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff hd2, hw, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · left; rw [hzw, show w = (⟨c, s0⟩ : ℂ) from Complex.ext hwre h]
    · right; rw [hzw, show w = (⟨c, -s0⟩ : ℂ) from Complex.ext hwre h]
  have hP : ∀ m : ℂ, ∃ L' η' : ℝ, 0 < η' ∧ ∀ F : ℝ → ℂ, ContinuousOn F (Icc (-L') L') →
      (∀ x, ‖F x‖ = 1) → (∀ x ∈ Icc (-L') L', ‖F x - g x‖ < η') → ‖m‖ = 1 → ℓ m = c →
      ∃ x ∈ Icc (-L') L', F x = m := by
    intro m
    by_cases hm : ‖m‖ = 1 ∧ ℓ m = c
    · have hmy : m ≠ y₀ := fun h => hcy (h ▸ hm.2)
      obtain ⟨x₀, hx₀⟩ := hgs m hm.1 hmy
      obtain ⟨x₁, x₂, η, -, hη, hhit⟩ := gbpt_hit g hg hg1 x₀ (hgl x₀)
      have hsub : Icc x₁ x₂ ⊆ Icc (-max |x₁| |x₂|) (max |x₁| |x₂|) := fun x hx =>
        ⟨by linarith [neg_abs_le x₁, le_max_left |x₁| |x₂|, hx.1],
          by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hx.2]⟩
      refine ⟨max |x₁| |x₂|, η, hη, fun F hF hF1 hcl _ _ => ?_⟩
      obtain ⟨x, hx, hFx⟩ := hhit F (hF.mono hsub) hF1 (fun x hx => hcl x (hsub hx))
      exact ⟨x, hsub hx, hFx.trans hx₀⟩
    · exact ⟨0, 1, one_pos, fun F _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  obtain ⟨L₁, η₁, hη₁, h₁⟩ := hP mp
  obtain ⟨L₂, η₂, hη₂, h₂⟩ := hP mm
  refine ⟨max L₁ L₂, min η₁ η₂, lt_min hη₁ hη₂,
    fun F hF hF1 hcl Γ P Q hPQ hΓ hΓ1 hΓP hΓQ => ?_⟩
  have hs1 : Icc (-L₁) L₁ ⊆ Icc (-max L₁ L₂) (max L₁ L₂) :=
    Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
  have hs2 : Icc (-L₂) L₂ ⊆ Icc (-max L₁ L₂) (max L₁ L₂) :=
    Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)
  have hcont : ContinuousOn (fun s => ℓ (Γ s)) (Icc P Q) :=
    Complex.continuous_re.comp_continuousOn (hΓ.mul continuousOn_const)
  have hcmem : c ∈ Icc (ℓ (Γ Q)) (ℓ (Γ P)) := by
    rw [hΓP, hΓQ, hℓq, hℓq']; constructor <;> linarith
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc' hPQ hcont hcmem
  refine ⟨s, hs, ?_⟩
  rcases hZ (Γ s) (hΓ1 s) hsc with h | h
  · obtain ⟨x, hx, hFx⟩ := h₁ F (hF.mono hs1) hF1
      (fun x hx => lt_of_lt_of_le (hcl x (hs1 hx)) (min_le_left _ _)) (h ▸ hΓ1 s) (h ▸ hsc)
    exact ⟨x, hs1 hx, h.trans hFx.symm⟩
  · obtain ⟨x, hx, hFx⟩ := h₂ F (hF.mono hs2) hF1
      (fun x hx => lt_of_lt_of_le (hcl x (hs2 hx)) (min_le_right _ _)) (h ▸ hΓ1 s) (h ▸ hsc)
    exact ⟨x, hs2 hx, h.trans hFx.symm⟩

theorem false_of_circleLoops_concentrate_aux (γ : ℕ → ℝ → ℂ) (hγc : ∀ k, Continuous (γ k))
    (hγ1 : ∀ k t, ‖γ k t‖ = 1) (hγp : ∀ k, Function.Periodic (γ k) 1)
    (hγi : ∀ k, InjOn (γ k) (Ico 0 1)) (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃)
    (h₁₃ : q₁ ≠ q₃) (hq₁ : ∀ k, γ k 0 = q₁) (hq₂ : ∀ k, γ k (1 / 4) = q₂)
    (hq₃ : ∀ k, γ k (1 / 2) = q₃) (τ : ℕ → ℝ → ℝ) (hτc : ∀ k, Continuous (τ k))
    (hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ Icc (-L) L, |τ k x - τ k 0| < δ)
    (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgl : ∀ x, ∃ ε > 0, InjOn g (ball x ε)) (y₀ : ℂ)
    (hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ y₀ → ∃ x, g x = y)
    (hconv : ∀ L : ℝ, TendstoUniformlyOn (fun k x => γ k (τ k x)) g atTop (Icc (-L) L)) :
    False := by
  have hq1 : ‖q₁‖ = 1 := by rw [← hq₁ 0]; exact hγ1 0 0
  have hq2 : ‖q₂‖ = 1 := by rw [← hq₂ 0]; exact hγ1 0 _
  have hq3 : ‖q₃‖ = 1 := by rw [← hq₃ 0]; exact hγ1 0 _
  obtain ⟨La, ηa, hηa, ka⟩ := gbpt_key g hg hg1 hgl y₀ hgs q₁ q₂ hq1 hq2 h₁₂
  obtain ⟨Lb, ηb, hηb, kb⟩ := gbpt_key g hg hg1 hgl y₀ hgs q₂ q₃ hq2 hq3 h₂₃
  obtain ⟨Lc, ηc, hηc, kc⟩ := gbpt_key g hg hg1 hgl y₀ hgs q₃ q₁ hq3 hq1 h₁₃.symm
  set L := max La (max Lb Lc) with hL
  set η := min ηa (min ηb ηc) with hη
  have hη0 : 0 < η := lt_min hηa (lt_min hηb hηc)
  obtain ⟨k, hkτ, hkU⟩ :=
    ((hτ L (1 / 8) (by norm_num)).and (Metric.tendstoUniformlyOn_iff.1 (hconv L) η hη0)).exists
  set F : ℝ → ℂ := fun x => γ k (τ k x) with hF
  have hFc : Continuous F := (hγc k).comp (hτc k)
  have hFg : ∀ x ∈ Icc (-L) L, ‖F x - g x‖ < η := fun x hx => by
    rw [← dist_eq_norm, dist_comm]; exact hkU x hx
  have hIL : ∀ L', L' ≤ L → Icc (-L') L' ⊆ Icc (-L) L := fun L' h =>
    Icc_subset_Icc (neg_le_neg h) h
  have hcl : ∀ L' η', L' ≤ L → η ≤ η' → ∀ x ∈ Icc (-L') L', ‖F x - g x‖ < η' :=
    fun L' η' h1 h2 x hx => lt_of_lt_of_le (hFg x (hIL L' h1 hx)) h2
  have hmod : ∀ s t, γ k s = γ k t → ∃ n : ℤ, s - t = n := by
    intro s t hst
    have hf : ∀ u, γ k u = γ k (Int.fract u) := fun u => by
      rw [Int.fract, show u - (⌊u⌋ : ℝ) = u - (⌊u⌋ : ℝ) * 1 by ring, (hγp k).sub_int_mul_eq]
    have := hγi k ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      (by rw [← hf, ← hf]; exact hst)
    exact Int.fract_eq_fract.1 this
  set r := Int.fract (τ k 0) with hr
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hrdef : τ k 0 = r + ⌊τ k 0⌋ := (Int.fract_add_floor _).symm
  have fin : ∀ s x, γ k s = F x → x ∈ Icc (-L) L → ∃ N : ℤ, |s - r - N| < 1 / 8 := by
    intro s x hsx hx
    obtain ⟨n, hn⟩ := hmod s (τ k x) hsx
    refine ⟨n + ⌊τ k 0⌋, ?_⟩
    have := hkτ x hx
    push_cast
    rw [show s - r - ((n : ℝ) + ⌊τ k 0⌋) = τ k x - τ k 0 by linarith]
    exact this
  have hγ1' : γ k 1 = q₁ := by
    rw [show (1 : ℝ) = 0 + 1 by ring, hγp k 0, hq₁]
  have hLa : La ≤ L := le_max_left _ _
  have hLb : Lb ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLc : Lc ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hηa' : η ≤ ηa := min_le_left _ _
  have hηb' : η ≤ ηb := (min_le_right _ _).trans (min_le_left _ _)
  have hηc' : η ≤ ηc := (min_le_right _ _).trans (min_le_right _ _)
  rcases lt_or_ge r (1 / 8) with hA | hA
  · obtain ⟨s, hs, x, hx, hsx⟩ := kb F hFc.continuousOn (fun x => hγ1 k _) (hcl Lb ηb hLb hηb')
      (γ k) (1 / 4) (1 / 2) (by norm_num) (hγc k).continuousOn (hγ1 k) (hq₂ k) (hq₃ k)
    obtain ⟨N, hN⟩ := fin s x hsx (hIL Lb hLb hx)
    obtain ⟨h1, h2⟩ := abs_lt.1 hN
    rcases gbpt_int_cases N with h | h | h <;> linarith [hs.1, hs.2]
  rcases lt_or_ge r (3 / 8) with hB | hB
  · obtain ⟨s, hs, x, hx, hsx⟩ := kc F hFc.continuousOn (fun x => hγ1 k _) (hcl Lc ηc hLc hηc')
      (γ k) (1 / 2) 1 (by norm_num) (hγc k).continuousOn (hγ1 k) (hq₃ k) hγ1'
    obtain ⟨N, hN⟩ := fin s x hsx (hIL Lc hLc hx)
    obtain ⟨h1, h2⟩ := abs_lt.1 hN
    rcases gbpt_int_cases N with h | h | h <;> linarith [hs.1, hs.2]
  rcases lt_or_ge r (7 / 8) with hC | hC
  · obtain ⟨s, hs, x, hx, hsx⟩ := ka F hFc.continuousOn (fun x => hγ1 k _) (hcl La ηa hLa hηa')
      (γ k) 0 (1 / 4) (by norm_num) (hγc k).continuousOn (hγ1 k) (hq₁ k) (hq₂ k)
    obtain ⟨N, hN⟩ := fin s x hsx (hIL La hLa hx)
    obtain ⟨h1, h2⟩ := abs_lt.1 hN
    rcases gbpt_int_cases N with h | h | h <;> linarith [hs.1, hs.2]
  · obtain ⟨s, hs, x, hx, hsx⟩ := kb F hFc.continuousOn (fun x => hγ1 k _) (hcl Lb ηb hLb hηb')
      (γ k) (1 / 4) (1 / 2) (by norm_num) (hγc k).continuousOn (hγ1 k) (hq₂ k) (hq₃ k)
    obtain ⟨N, hN⟩ := fin s x hsx (hIL Lb hLb hx)
    obtain ⟨h1, h2⟩ := abs_lt.1 hN
    rcases gbpt_int_cases N with h | h | h <;> linarith [hs.1, hs.2]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

theorem solution (γ : ℕ → ℝ → ℂ) (hγc : ∀ k, Continuous (γ k))
    (hγ1 : ∀ k t, ‖γ k t‖ = 1) (hγp : ∀ k, Function.Periodic (γ k) 1)
    (hγi : ∀ k, InjOn (γ k) (Ico 0 1)) (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃)
    (h₁₃ : q₁ ≠ q₃) (hq₁ : ∀ k, γ k 0 = q₁) (hq₂ : ∀ k, γ k (1 / 4) = q₂)
    (hq₃ : ∀ k, γ k (1 / 2) = q₃) (τ : ℕ → ℝ → ℝ) (hτc : ∀ k, Continuous (τ k))
    (hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ Icc (-L) L, |τ k x - τ k 0| < δ)
    (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgl : ∀ x, ∃ ε > 0, InjOn g (ball x ε)) (y₀ : ℂ)
    (hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ y₀ → ∃ x, g x = y)
    (hconv : ∀ L : ℝ, TendstoUniformlyOn (fun k x => γ k (τ k x)) g atTop (Icc (-L) L)) :
    False :=
  false_of_circleLoops_concentrate_aux γ hγc hγ1 hγp hγi q₁ q₂ q₃ h₁₂ h₂₃ h₁₃ hq₁ hq₂ hq₃ τ hτc hτ g hg hg1 hgl y₀ hgs hconv
