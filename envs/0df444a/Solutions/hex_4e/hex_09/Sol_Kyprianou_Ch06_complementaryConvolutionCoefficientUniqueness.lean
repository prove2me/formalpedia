-- Prove2me | solution 1 for Kyprianou.Ch06.complementaryConvolutionCoefficientUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:34:49.169328+00:00
-- url     : https://prove2.me/submissions/a2e756c4-382e-46b0-aeaa-42b1df86135d

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Two normalized convolution factorizations with complementary supports
are uniquely determined degree by degree. -/
theorem solution (a b c d : Nat → Measure Real)
    (ha : ∀ n, IsFiniteMeasure (a n)) (hb : ∀ n, IsFiniteMeasure (b n))
    (hc : ∀ n, IsFiniteMeasure (c n)) (hd : ∀ n, IsFiniteMeasure (d n))
    (h0a : a 0 = Measure.dirac 0) (h0b : b 0 = Measure.dirac 0)
    (h0c : c 0 = Measure.dirac 0) (h0d : d 0 = Measure.dirac 0)
    (U : Set Real) (hU : MeasurableSet U)
    (hsa : ∀ n > 0, ∀ᵐ x ∂a n, x ∈ U)
    (hsb : ∀ n > 0, ∀ᵐ x ∂b n, x ∈ Uᶜ)
    (hsc : ∀ n > 0, ∀ᵐ x ∂c n, x ∈ U)
    (hsd : ∀ n > 0, ∀ᵐ x ∂d n, x ∈ Uᶜ)
    (he : ∀ n : Nat, (∑ i ∈ Finset.range (n+1), (a i).conv (b (n-i))) =
        ∑ i ∈ Finset.range (n+1), (c i).conv (d (n-i))) :
    ∀ n, a n = c n ∧ b n = d n := by
  let (n : Nat) : IsFiniteMeasure (a n) := ha n
  let (n : Nat) : IsFiniteMeasure (b n) := hb n
  let (n : Nat) : IsFiniteMeasure (c n) := hc n
  let (n : Nat) : IsFiniteMeasure (d n) := hd n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,h0a,h0b,h0c,h0d]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hmid : (∑ i ∈ Finset.range k, (a (i+1)).conv (b (k-i))) =
          ∑ i ∈ Finset.range k, (c (i+1)).conv (d (k-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [(ih (i+1) (by omega)).1,(ih (k-i) (by omega)).2]
      have hsplit (f g : Nat → Measure Real)
          (hf : f 0 = Measure.dirac 0) (hg : g 0 = Measure.dirac 0)
          (hF : IsFiniteMeasure (f (k+1))) (hG : IsFiniteMeasure (g (k+1))) :
          (∑ i ∈ Finset.range (k+1+1), (f i).conv (g (k+1-i))) =
          (∑ i ∈ Finset.range k, (f (i+1)).conv (g (k-i))) + g (k+1) + f (k+1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hg, Measure.conv_dirac_zero]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero,hf,Measure.dirac_zero_conv]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [show k+1-(i+1)=k-i by omega]
      have h := (hsplit a b h0a h0b (ha _) (hb _)).symm.trans
        ((he (k+1)).trans (hsplit c d h0c h0d (hc _) (hd _)))
      rw [hmid] at h
      have hsum : a (k+1)+b (k+1) = c (k+1)+d (k+1) := by
        ext A hA
        have hh := congrArg (fun mu : Measure Real => mu A) h
        simp only [Measure.add_apply,Measure.finsetSum_apply] at hh ⊢
        have hfin : (∑ i ∈ Finset.range k, ((c (i+1)).conv (d (k-i))) A) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
        apply (ENNReal.add_right_inj hfin).mp
        simpa only [add_assoc,add_left_comm,add_comm] using hh
      have hsupport (mu : Measure Real) (V : Set Real)
          (hm : ∀ᵐ x ∂mu, x ∈ V) : mu.restrict Vᶜ = 0 := by
        apply Measure.restrict_eq_zero.mpr
        exact ae_iff.mp hm
      have hap := Measure.restrict_eq_self_of_ae_mem (hsa (k+1) (by omega))
      have hcp := Measure.restrict_eq_self_of_ae_mem (hsc (k+1) (by omega))
      have hbn := Measure.restrict_eq_self_of_ae_mem (hsb (k+1) (by omega))
      have hdn := Measure.restrict_eq_self_of_ae_mem (hsd (k+1) (by omega))
      have haz := hsupport _ _ (hsa (k+1) (by omega))
      have hcz := hsupport _ _ (hsc (k+1) (by omega))
      have hbz := hsupport _ _ (hsb (k+1) (by omega))
      have hdz := hsupport _ _ (hsd (k+1) (by omega))
      constructor
      · have hh := congrArg (fun mu : Measure Real => mu.restrict U) hsum
        simpa [Measure.restrict_add,hap,hcp,show (b (k+1)).restrict U = 0 by simpa only [compl_compl] using hbz,show (d (k+1)).restrict U = 0 by simpa only [compl_compl] using hdz] using hh
      · have hh := congrArg (fun mu : Measure Real => mu.restrict Uᶜ) hsum
        simpa [Measure.restrict_add,haz,hcz,hbn,hdn] using hh
