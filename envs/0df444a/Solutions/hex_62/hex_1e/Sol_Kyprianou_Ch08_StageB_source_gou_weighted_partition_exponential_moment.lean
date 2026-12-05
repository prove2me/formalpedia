-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_weighted_partition_exponential_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:13:37.206778+00:00
-- url     : https://prove2.me/submissions/f4e05dc2-3114-4cbf-ba69-1e0a863081d9

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Moments.Basic

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (n : ℕ) (T : Fin (n+1) → ℝ≥0) (hT : Monotone T)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    let Δ i := T i.succ - T i.castSucc
    let Q w := ∑ i : Fin n, b i * (D.X (T i.succ) w - D.X (T i.castSucc) w)
    Integrable (fun w => Real.exp (Q w)) P ∧
      (∫ w, Real.exp (Q w) ∂P) =
        Real.exp (∑ i : Fin n, (Δ i : ℝ) * ψ (b i)) := by
  classical
  let Δ (i : Fin n) := T i.succ - T i.castSucc
  let X (i : Fin n) (w : Ω) := D.X (T i.succ) w - D.X (T i.castSucc) w
  let Y (i : Fin n) (w : Ω) := b i * X i w
  have h0 (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
  have hLaw (i : Fin n) : IdentDistrib (X i) (D.X (Δ i)) P P := by
    have hle : T i.castSucc ≤ T i.succ := hT (Fin.castSucc_lt_succ (i := i)).le
    have ht : T i.castSucc + Δ i = T i.succ := add_tsub_cancel_of_le hle
    have hh := D.levy.stationary_increments (T i.castSucc) (Δ i)
    change IdentDistrib (fun w => D.X (T i.castSucc + Δ i) w - D.X (T i.castSucc) w)
      (fun w => D.X (Δ i) w - D.X 0 w) P P at hh
    rw [ht] at hh
    simpa only [h0,sub_zero] using hh
  have hInX : iIndepFun X P := D.levy.indep_increments n T hT
  have hIn : iIndepFun Y P := hInX.comp
    (fun i x => b i*x) (fun i => measurable_const.mul measurable_id)
  have hmY (i : Fin n) : Measurable (Y i) :=
    (measurable_const.mul ((hLaw i).aemeasurable_fst.nullMeasurable.measurable_of_complete))
  have hActual (t : ℝ≥0) (v : ℝ) (hv : 0 ≤ v) :
      Integrable (fun w => Real.exp (v*D.X t w)) P ∧
        (∫ w, Real.exp (v*D.X t w) ∂P) = Real.exp ((t:ℝ)*ψ v) := by
    by_cases ht : t = 0
    · subst t
      simp only [h0,mul_zero,NNReal.coe_zero,zero_mul,Real.exp_zero]
      exact ⟨integrable_const _,by simp⟩
    · obtain ⟨hi,hL⟩ := hψ v t hv (pos_iff_ne_zero.mpr ht)
      change Integrable (fun w => Real.exp (v*D.X t w)) P at hi
      change ψ v = Real.log (∫ w, Real.exp (v*D.X t w) ∂P) / (t:ℝ) at hL
      have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
      have he := (eq_div_iff ht').mp hL
      refine ⟨hi,?_⟩
      rw [mul_comm (t:ℝ) (ψ v),he,Real.exp_log (integral_exp_pos hi)]
  have hTerm (i : Fin n) : Integrable (fun w => Real.exp (Y i w)) P ∧
      (∫ w, Real.exp (Y i w) ∂P) = Real.exp ((Δ i:ℝ)*ψ (b i)) := by
    have h := (hLaw i).comp (u := fun x => Real.exp (b i*x))
      ((measurable_const.mul measurable_id).exp)
    exact ⟨h.integrable_iff.mpr (hActual (Δ i) (b i) (hb i)).1,
      h.integral_eq.trans (hActual (Δ i) (b i) (hb i)).2⟩
  refine ⟨?_,?_⟩
  · have h := hIn.integrable_exp_mul_sum (t := 1) hmY (s := Finset.univ)
      (fun i _ => (by simpa only [one_mul] using (hTerm i).1))
    simpa only [one_mul,Finset.sum_apply] using h
  · change (∫ w, Real.exp (∑ i : Fin n, Y i w) ∂P) = _
    have h := hIn.mgf_sum₀ (t := 1) (fun i => (hmY i).aemeasurable) Finset.univ
    simp only [mgf,one_mul,Finset.sum_apply] at h
    rw [h]
    simp_rw [fun i => (hTerm i).2]
    exact (Real.exp_sum _ _).symm
