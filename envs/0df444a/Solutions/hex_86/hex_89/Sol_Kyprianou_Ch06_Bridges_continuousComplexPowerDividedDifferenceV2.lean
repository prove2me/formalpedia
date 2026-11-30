-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.continuousComplexPowerDividedDifferenceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:32:32.759781+00:00
-- url     : https://prove2.me/submissions/b9de6d3c-2dfc-4730-9b5a-3e37d13f4b2c

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false
private abbrev U := Set.Icc (0 : Real) 1

theorem solution (a : Complex) (ha : 0 < a.re) :
    ∃ P G : C(U,Complex),
      (∀ x, P x = (↑(x : Real) : Complex)^a) ∧
      (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) ∧
      G ⟨1,by norm_num⟩ = -a ∧
      (∀ (x : U) (t : Real), 0 ≤ t → (x : Real) = Real.exp (-t) →
        P x = Complex.exp (-a*(t : Complex))) := by
  classical
  let p : Real → Complex := fun x => (x : Complex)^a
  have hp (x : Real) (hx : 0 < x) : ContinuousAt p x := by
    have hlog := (Complex.hasDerivAt_log (z := (x : Complex))
      (Complex.ofReal_mem_slitPlane.mpr hx)).continuousAt
    have h1 : ContinuousAt (fun y : Complex => Complex.log y * a) (x : Complex) :=
      hlog.mul continuousAt_const
    have h2 : ContinuousAt (fun y : Real => Complex.log (y : Complex)*a) x :=
      h1.comp Complex.continuous_ofReal.continuousAt
    have h : ContinuousAt (fun y : Real => Complex.exp (Complex.log (y : Complex)*a)) x :=
      Complex.continuous_exp.continuousAt.comp h2
    have he : (fun y : Real => Complex.exp (Complex.log (y : Complex)*a)) =ᶠ[𝓝 x] p := by
      filter_upwards [eventually_ne_nhds (ne_of_gt hx)] with y hy
      exact (Complex.cpow_def_of_ne_zero (by exact_mod_cast hy) a).symm
    exact h.congr_of_eventuallyEq he.symm
  have hp0 : ContinuousAt p 0 := by
    have h := Complex.continuousAt_cpow_zero_of_re_pos ha
    have hf : ContinuousAt (fun x : Real => ((x : Complex),a)) 0 :=
      Complex.continuous_ofReal.continuousAt.prodMk continuousAt_const
    have hh := h.comp (f := fun x : Real => ((x : Complex),a)) (x := (0:Real)) (by simpa using hf)
    exact hh
  have hpc : ContinuousOn p (Set.Icc (0 : Real) 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with he | hpos
    · subst x
      exact hp0.continuousWithinAt
    · exact (hp x hpos).continuousWithinAt
  let g : Real → Complex := Function.update (fun x => (p x-1)/(↑(1-x) : Complex)) 1 (-a)
  have hpone : p 1 = 1 := by simp [p]
  have hder : HasDerivAt p a 1 := by
    have h := (((Complex.hasDerivAt_log (z := 1) (by simp)).mul_const a).cexp).comp_ofReal
    have hh : HasDerivAt (fun x : Real => Complex.exp (Complex.log (x : Complex)*a)) a 1 := by simpa using h
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (show (1:Real) ≠ 0 by norm_num)] with x hx
    exact Complex.cpow_def_of_ne_zero (x := (x : Complex)) (by exact_mod_cast hx) a
  have hg1 : ContinuousAt g 1 := by
    apply continuousAt_update_same.mpr
    have hh := hder.tendsto_slope.neg
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 1 := hx
    have hd : (↑(1-x) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
    have hd' : (↑(x-1) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    simp only [slope,hpone,vsub_eq_sub,Complex.real_smul,div_eq_mul_inv]
    push_cast at hd hd' ⊢
    field_simp
    ring
  have hgc : ContinuousOn g (Set.Icc (0 : Real) 1) := by
    intro x hx
    by_cases he : x = 1
    · subst x
      exact hg1.continuousWithinAt
    · apply (continuousWithinAt_update_of_ne he).mpr
      have hh : ContinuousWithinAt (fun x : Real => (↑(1-x) : Complex)) (Icc 0 1) x :=
        (show Continuous (fun x : Real => (↑(1-x) : Complex)) by fun_prop).continuousWithinAt
      exact ((hpc x hx).sub continuousWithinAt_const).div hh (by exact_mod_cast sub_ne_zero.mpr (Ne.symm he))
  let P : C(U,Complex) := ⟨fun x => p x, continuousOn_iff_continuous_restrict.mp hpc⟩
  let G : C(U,Complex) := ⟨fun x => g x, continuousOn_iff_continuous_restrict.mp hgc⟩
  refine ⟨P,G,fun _ => rfl,?_,?_,?_⟩
  · intro x
    change p x-1 = (↑(1-(x : Real)) : Complex)*g x
    by_cases he : (x : Real) = 1
    · simp [he,hpone,g]
    · rw [show g x = (p x-1)/(↑(1-(x : Real)) : Complex) from Function.update_of_ne he _ _]
      have hn : (↑(1-(x : Real)) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm he)
      field_simp
  · change g 1 = _
    simp [g]
  · intro x t ht he
    change (↑(x : Real) : Complex)^a = _
    rw [he,Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.exp_ne_zero (-t)),← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    push_cast
    congr 1
    ring
