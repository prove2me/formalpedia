-- Prove2me | solution 1 for Mata2024.Bridges.signedPayoffChordFromL1Gap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:27.589396+00:00
-- url     : https://prove2.me/submissions/6910f524-82dd-4c02-bef2-6166220d1f40

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0≤C)
    (hL : ∀ x y, |w x-w y| ≤ C*|x-y|)
    (B : A→ℝ) (hmB : Measurable B) (s : A→ℝ)
    (k : ℝ) (hk : |k|=1)
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (hs : ∀ᵐ a ∂μ,m a=1 → Tendsto (fun ε : ℝ => (w (B a+k*ε)-w (B a))/(k*ε))
      (𝓝[>]0) (𝓝 (s a)))
    (d : ℝ→A→ℝ) (hmd : ∀ ε,Measurable (d ε))
    (hD : ∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ a ∂μ,d ε a∈Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a, |d ε a-m a| ∂μ) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,(w (B a+k*ε*d ε a)-w (B a))/(k*ε) ∂μ) (𝓝[>]0)
      (𝓝 (∫ a,m a*s a ∂μ)) := by
  let Q (ε : ℝ) (a : A) := (w (B a+k*ε*d ε a)-w (B a))/(k*ε)
  let G (ε : ℝ) (a : A) := m a*((w (B a+k*ε)-w (B a))/(k*ε))
  have hmG (ε : ℝ) : Measurable (G ε) :=
    hm.mul (((hw.comp (hmB.add_const (k*ε))).sub (hw.comp hmB)).div_const _)
  have hmQ (ε : ℝ) : Measurable (Q ε) :=
    ((hw.comp (hmB.add ((hmd ε).const_mul (k*ε)))).sub (hw.comp hmB)).div_const _
  have H (ε : ℝ) (hε : 0<ε) (a : A) (u v : ℝ) :
      |(w (B a+k*ε*u)-w (B a))/(k*ε)-(w (B a+k*ε*v)-w (B a))/(k*ε)|≤C*|u-v| := by
    have H := hL (B a+k*ε*u) (B a+k*ε*v)
    have e : B a+k*ε*u-(B a+k*ε*v)=k*ε*(u-v) := by ring
    rw [← sub_div,abs_div,abs_mul, hk, abs_of_pos hε,one_mul,div_le_iff₀ hε,
      show w (B a+k*ε*u)-w (B a)-(w (B a+k*ε*v)-w (B a)) =
        w (B a+k*ε*u)-w (B a+k*ε*v) by ring]
    rw [e,abs_mul (k*ε),abs_mul k ε,hk,abs_of_pos hε,one_mul] at H
    simpa only [mul_assoc,mul_left_comm,mul_comm] using H
  have he (ε : ℝ) (a : A) : G ε a=(w (B a+k*ε*m a)-w (B a))/(k*ε) := by
    rcases hM a with h|h <;> simp [G,h]
  have hmI (a : A) : m a∈Icc (0:ℝ) 1 := by rcases hM a with h|h <;> simp [h]
  have hB (ε : ℝ) (hε : 0<ε) (a : A) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      ‖(w (B a+k*ε*u)-w (B a))/(k*ε)‖≤C := by
    have h := H ε hε a u 0
    simp only [mul_zero,add_zero,sub_self,zero_div,sub_zero,abs_of_nonneg hu.1] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hu.2 hC)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>]0,0<ε := self_mem_nhdsWithin
  have hGI (ε : ℝ) (hε : 0<ε) : Integrable (G ε) μ :=
    Integrable.of_bound (hmG ε).aestronglyMeasurable C (ae_of_all _ (fun a => by rw [he]; exact hB ε hε a _ (hmI a)))
  have hGD : ∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ a ∂μ,‖G ε a‖≤C := hp.mono
    (fun ε he₀ => ae_of_all _ (fun a => by rw [he]; exact hB ε he₀ a _ (hmI a)))
  have hDCT := tendsto_integral_filter_of_dominated_convergence (F:=G) (f:=fun a => m a*s a)
    (fun _ : A => C) (Eventually.of_forall (fun ε => (hmG ε).aestronglyMeasurable))
    hGD (integrable_const C) (by
      filter_upwards [hs] with a ha
      rcases hM a with h|h
      · simpa only [G,h,zero_mul] using (tendsto_const_nhds (x:=(0:ℝ)))
      · simpa only [G,h,one_mul] using ha h)
  have hDiff : ∀ᶠ ε : ℝ in 𝓝[>]0,
      ‖(∫ a,Q ε a ∂μ)-(∫ a,G ε a ∂μ)‖≤C*(∫ a,|d ε a-m a| ∂μ) := by
    filter_upwards [hp,hD] with ε hε hd
    have hQI : Integrable (Q ε) μ := Integrable.of_bound
      (hmQ ε).aestronglyMeasurable C (hd.mono (fun a h => hB ε hε a _ h))
    have hi : Integrable (fun a => |d ε a-m a|) μ :=
      Integrable.of_bound (((hmd ε).sub hm).abs.aestronglyMeasurable) 1 (hd.mono (fun a h => by
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        constructor <;> linarith [h.1,h.2,(hmI a).1,(hmI a).2]))
    rw [Real.norm_eq_abs,← integral_sub hQI (hGI ε hε),← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((hQI.sub (hGI ε hε)).abs) (hi.const_mul C) (ae_of_all _ (fun a => ?_)))
    change |Q ε a-G ε a|≤C*|d ε a-m a|
    rw [he]
    exact H ε hε a _ _
  have ht : Tendsto (fun ε => C*(∫ a,|d ε a-m a| ∂μ)) (𝓝[>]0) (𝓝 0) := by
    simpa only [mul_zero] using hL1.const_mul C
  have hZ := squeeze_zero_norm' hDiff ht
  simpa only [sub_add_cancel,zero_add] using hZ.add hDCT
