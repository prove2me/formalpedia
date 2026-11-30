-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.remark_6_square_mixable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:33:25.728509+00:00
-- url     : https://prove2.me/submissions/b1e25fd3-0504-4a19-8923-9efe137c9421

import Mathlib
import Definitions.hex_dd.hex_a2.Def_FoundationsRL_OnlineLearning_Losses
import Definitions.hex_1a.hex_66.Def_FoundationsRL_OnlineLearning_Mixable

namespace EWVIIIR6
open FoundationsRL.OnlineLearning Real Set

/-- `k(s) = (1 - 1/s) e^{4s-2}`. -/
noncomputable def kf (s : ℝ) : ℝ := (1 - s⁻¹) * Real.exp (4 * s - 2)

theorem kf_hasDeriv (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt kf (Real.exp (4 * s - 2) * (2 - s⁻¹) ^ 2) s := by
  have h1 := (hasDerivAt_inv hs).const_sub 1
  have h2 := (((hasDerivAt_id' s).const_mul 4).sub_const 2).exp
  have h3 := h1.mul h2
  have h4 : HasDerivAt kf _ s := h3
  convert h4 using 1
  field_simp
  ring

theorem kf_mono : MonotoneOn kf (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro s hs
    exact (kf_hasDeriv s (ne_of_gt hs)).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro s hs
    exact (kf_hasDeriv s (ne_of_gt hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro s hs
    rw [(kf_hasDeriv s (ne_of_gt hs)).deriv]
    positivity

/-- `s(A) = √(-(1/2) log A)`. -/
noncomputable def sA (A : ℝ) : ℝ := Real.sqrt (-(1 / 2) * Real.log A)

/-- `φ(A) = exp(-2 (1 - s(A))²)`. -/
noncomputable def phi (A : ℝ) : ℝ := Real.exp (-2 * (1 - sA A) ^ 2)

theorem sA_pos (A : ℝ) (hA : A ∈ Ioo (Real.exp (-2)) 1) : 0 < sA A := by
  have hA0 : 0 < A := lt_trans (Real.exp_pos _) hA.1
  have hlog : Real.log A < 0 := Real.log_neg hA0 hA.2
  exact Real.sqrt_pos.2 (by linarith)

theorem sA_anti {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : sA B ≤ sA A := by
  unfold sA
  apply Real.sqrt_le_sqrt
  have := Real.log_le_log hA hAB
  linarith

theorem phi_hasDeriv (A : ℝ) (hA : A ∈ Ioo (Real.exp (-2)) 1) :
    HasDerivAt phi (kf (sA A)) A := by
  have hA0 : 0 < A := lt_trans (Real.exp_pos _) hA.1
  have hlog : Real.log A < 0 := Real.log_neg hA0 hA.2
  have hG : 0 < -(1 / 2) * Real.log A := by linarith
  have hs : 0 < sA A := sA_pos A hA
  have hss : sA A ^ 2 = -(1 / 2) * Real.log A := Real.sq_sqrt hG.le
  have hAinv : A⁻¹ = Real.exp (2 * sA A ^ 2) := by
    rw [hss, show 2 * (-(1 / 2) * Real.log A) = -Real.log A by ring, Real.exp_neg,
      Real.exp_log hA0]
  have hd1 : HasDerivAt (fun A => -(1 / 2) * Real.log A) (-(1 / 2) * A⁻¹) A :=
    (Real.hasDerivAt_log hA0.ne').const_mul _
  have hd2 : HasDerivAt sA (-(1 / 2) * A⁻¹ / (2 * sA A)) A := hd1.sqrt hG.ne'
  have hΦ : HasDerivAt (fun s => Real.exp (-2 * (1 - s) ^ 2))
      (Real.exp (-2 * (1 - sA A) ^ 2) * (4 * (1 - sA A))) (sA A) := by
    have h := ((((hasDerivAt_id' (sA A)).const_sub 1).pow 2).const_mul (-2 : ℝ)).exp
    have h' : HasDerivAt (fun s => Real.exp (-2 * (1 - s) ^ 2)) _ (sA A) := h
    convert h' using 1
    simp
    ring
  have hc := hΦ.comp A hd2
  have hc' : HasDerivAt phi _ A := hc
  convert hc' using 1
  rw [hAinv]
  have e : Real.exp (4 * sA A - 2) = Real.exp (-2 * (1 - sA A) ^ 2) * Real.exp (2 * sA A ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  unfold kf
  rw [e]
  field_simp
  ring

theorem phi_concave : ConcaveOn ℝ (Icc (Real.exp (-2)) 1) phi := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · have hlog : ContinuousOn Real.log (Icc (Real.exp (-2)) 1) :=
      Real.continuousOn_log.mono fun A hA => by
        simp only [mem_compl_iff, mem_singleton_iff]
        exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hA.1)
    have hg : Continuous fun L : ℝ => Real.exp (-2 * (1 - Real.sqrt (-(1 / 2) * L)) ^ 2) := by
      fun_prop
    exact hg.comp_continuousOn hlog
  · rw [interior_Icc]
    intro A hA
    exact (phi_hasDeriv A hA).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro A hA B hB hAB
    rw [(phi_hasDeriv A hA).deriv, (phi_hasDeriv B hB).deriv]
    exact kf_mono (sA_pos B hB) (sA_pos A hA)
      (sA_anti (lt_trans (Real.exp_pos _) hA.1) hAB)

/-- Hölder's inequality in exponential form, via convexity of `exp`. -/
theorem holder_exp {ι : Type*} (s : Finset ι) (q α β : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (LA LB : ℝ)
    (hA : ∑ i ∈ s, q i * Real.exp (α i) ≤ Real.exp LA)
    (hB : ∑ i ∈ s, q i * Real.exp (β i) ≤ Real.exp LB) :
    ∑ i ∈ s, q i * Real.exp ((1 - b) * α i + b * β i) ≤ Real.exp ((1 - b) * LA + b * LB) := by
  set E := Real.exp ((1 - b) * LA + b * LB) with hE
  have hpt : ∀ i, Real.exp ((1 - b) * α i + b * β i) ≤
      E * ((1 - b) * Real.exp (α i - LA) + b * Real.exp (β i - LB)) := by
    intro i
    have hc := convexOn_exp.2 (mem_univ (α i - LA)) (mem_univ (β i - LB))
      (by linarith : (0 : ℝ) ≤ 1 - b) hb0 (by ring)
    simp only [smul_eq_mul] at hc
    calc Real.exp ((1 - b) * α i + b * β i)
        = E * Real.exp ((1 - b) * (α i - LA) + b * (β i - LB)) := by
          rw [hE, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  have hb1' : (0 : ℝ) ≤ 1 - b := by linarith
  calc ∑ i ∈ s, q i * Real.exp ((1 - b) * α i + b * β i)
      ≤ ∑ i ∈ s, q i * (E * ((1 - b) * Real.exp (α i - LA) + b * Real.exp (β i - LB))) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i) (hq i hi)
    _ = E * ((1 - b) * Real.exp (-LA) * ∑ i ∈ s, q i * Real.exp (α i) +
          b * Real.exp (-LB) * ∑ i ∈ s, q i * Real.exp (β i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ E * ((1 - b) * Real.exp (-LA) * Real.exp LA + b * Real.exp (-LB) * Real.exp LB) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = E := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        simp

end EWVIIIR6

open FoundationsRL.OnlineLearning EWVIIIR6 in
theorem solution {X : Type*} (F : Finset (X → ℝ))
    (hF : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    IsMixableWith (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) squareLoss F 2 1 := by
  intro x q hq hq1
  have hAf : ∀ f ∈ F, Real.exp (-2 * f x ^ 2) ∈ Set.Icc (Real.exp (-2)) 1 := by
    intro f hf
    obtain ⟨h0, h1⟩ := hF f hf x
    constructor
    · exact Real.exp_le_exp.2 (by nlinarith)
    · exact Real.exp_le_one_iff.2 (by nlinarith)
  set A0 := ∑ f ∈ F, q f * Real.exp (-2 * f x ^ 2) with hA0
  have hA0lo : Real.exp (-2) ≤ A0 := by
    calc Real.exp (-2) = ∑ f ∈ F, q f * Real.exp (-2) := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ A0 := Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hAf f hf).1 (hq f hf)
  have hA0hi : A0 ≤ 1 := by
    calc A0 ≤ ∑ f ∈ F, q f * 1 :=
          Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hAf f hf).2 (hq f hf)
      _ = 1 := by rw [← Finset.sum_mul, hq1, one_mul]
  have hA0pos : 0 < A0 := lt_of_lt_of_le (Real.exp_pos _) hA0lo
  have hl1 : -2 ≤ Real.log A0 := by
    have := Real.log_le_log (Real.exp_pos _) hA0lo
    rwa [Real.log_exp] at this
  have hl2 : Real.log A0 ≤ 0 := Real.log_nonpos hA0pos.le hA0hi
  have hG0 : 0 ≤ -(1 / 2) * Real.log A0 := by linarith
  set u := sA A0 with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by
    rw [hu, sA, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have huA : Real.exp (-2 * u ^ 2) = A0 := by
    rw [hu, sA, Real.sq_sqrt hG0, show -2 * (-(1 / 2) * Real.log A0) = Real.log A0 by ring,
      Real.exp_log hA0pos]
  have hJ := phi_concave.le_map_sum (t := F) (w := q) (p := fun f => Real.exp (-2 * f x ^ 2))
    hq hq1 hAf
  simp only [smul_eq_mul] at hJ
  have hφf : ∀ f ∈ F, phi (Real.exp (-2 * f x ^ 2)) = Real.exp (-2 * squareLoss (f x) 1) := by
    intro f hf
    unfold phi sA
    rw [Real.log_exp, show -(1 / 2) * (-2 * f x ^ 2) = f x ^ 2 by ring,
      Real.sqrt_sq (hF f hf x).1]
    simp only [squareLoss]
    ring_nf
  rw [Finset.sum_congr rfl (fun f hf => by rw [hφf f hf])] at hJ
  have hB : ∑ f ∈ F, q f * Real.exp (-2 * squareLoss (f x) 1) ≤
      Real.exp (-2 * squareLoss u 1) := by
    calc _ ≤ phi A0 := hJ
      _ = _ := by unfold phi; rw [← hu]; simp only [squareLoss]; ring_nf
  refine ⟨u, ⟨hu0, hu1⟩, fun b hb => ?_⟩
  have hH := holder_exp F q (fun f => -2 * f x ^ 2) (fun f => -2 * squareLoss (f x) 1) hq b
    hb.1 hb.2 (-2 * u ^ 2) (-2 * squareLoss u 1) (by rw [huA]) hB
  have e1 : ∀ f : X → ℝ, Real.exp (-2 * squareLoss (f x) b) = Real.exp (2 * b * (1 - b)) *
      Real.exp ((1 - b) * (-2 * f x ^ 2) + b * (-2 * squareLoss (f x) 1)) := by
    intro f; rw [← Real.exp_add]; congr 1; simp only [squareLoss]; ring
  have e2 : Real.exp (-2 * squareLoss u b) = Real.exp (2 * b * (1 - b)) *
      Real.exp ((1 - b) * (-2 * u ^ 2) + b * (-2 * squareLoss u 1)) := by
    rw [← Real.exp_add]; congr 1; simp only [squareLoss]; ring
  have hS : ∑ f ∈ F, q f * Real.exp (-2 * squareLoss (f x) b) ≤
      Real.exp (-2 * squareLoss u b) := by
    rw [e2]
    simp_rw [e1]
    calc ∑ f ∈ F, q f * (Real.exp (2 * b * (1 - b)) *
          Real.exp ((1 - b) * (-2 * f x ^ 2) + b * (-2 * squareLoss (f x) 1)))
        = Real.exp (2 * b * (1 - b)) * ∑ f ∈ F, q f *
          Real.exp ((1 - b) * (-2 * f x ^ 2) + b * (-2 * squareLoss (f x) 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
  have hSpos : 0 < ∑ f ∈ F, q f * Real.exp (-2 * squareLoss (f x) b) := by
    have : Real.exp (-2) ≤ ∑ f ∈ F, q f * Real.exp (-2 * squareLoss (f x) b) := by
      calc Real.exp (-2) = ∑ f ∈ F, q f * Real.exp (-2) := by
            rw [← Finset.sum_mul, hq1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun f hf => by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hq f hf)
            obtain ⟨h0, h1⟩ := hF f hf x
            obtain ⟨hb0, hb1⟩ := hb
            simp only [squareLoss]
            nlinarith
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hlog := Real.log_le_log hSpos hS
  rw [Real.log_exp] at hlog
  show squareLoss u b ≤ -(1 / 2) * Real.log (∑ f ∈ F, q f * Real.exp (-2 * squareLoss (f x) b))
  linarith
