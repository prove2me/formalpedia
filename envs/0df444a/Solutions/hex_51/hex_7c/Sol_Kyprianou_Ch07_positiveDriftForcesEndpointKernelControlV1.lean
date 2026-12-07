-- Prove2me | solution 1 for Kyprianou.Ch07.positiveDriftForcesEndpointKernelControlV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T13:15:29.450482+00:00
-- url     : https://prove2.me/submissions/1b058db7-1d1a-4608-8c44-7b55e5951313

import Mathlib
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option autoImplicit false

theorem solution (Pi PiPos PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ)
    (d : ℝ) (c C Kn : NNReal) (hd : 0 < d) (hc : 0 < c)
    (hm : Measurable Aminus)
    (hDom : Pi.restrict (Ioc 0 1) ≤ PiPos.restrict (Ioc 0 1))
    (hA : ∀ t : ℝ, t ∈ Ioc 0 1 → d ≤ Aplus t ∧ 0 < Aminus t)
    (hDown : ∀ t : ℝ, t ∈ Ioc 0 1 →
      ENNReal.ofReal (Aminus t) ≤ (C : ENNReal) *
        (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg))
    (hUp : (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos)
      ≤ ENNReal.ofReal (Aplus 1))
    (B : ℝ → ENNReal) (hBfin : B 1 < ⊤)
    (hKernel : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg) = B t + (Kn:ENNReal)*ENNReal.ofReal t ∧
      ENNReal.ofReal t * B 1 ≤ B t ∧ B t ≤ B 1)
    (hZero : B 1 = 0 → (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) :
    ∃ D : NNReal, 0 < D ∧ ∀ t : ℝ, t ∈ Ioc 0 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg) ≤ (D:ENNReal)*B t := by
  classical
  set K : ℝ := (C : ℝ) * (Kn : ℝ) / d with hKdef
  have hKnonneg : 0 ≤ K := by
    rw [hKdef]; positivity
  have key : B 1 ≠ 0 := by
    intro hB0
    have hAmBound : ∀ t ∈ Ioc 0 1, Aminus t ≤ K * t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      obtain ⟨hK1, hK2, hK3⟩ := hKernel t ht0 ht1
      have hBt : B t = 0 := le_antisymm (hK3.trans_eq hB0) zero_le
      have hIneg :
          (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg)
            = (Kn:ENNReal)*ENNReal.ofReal t := by
        rw [hK1, hBt, zero_add]
      have hIntBound :
          (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
            ≤ ENNReal.ofReal (1/d) *
              (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) := by
        calc (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
            ≤ ∫⁻ z in Ioc 0 1,
                (ENNReal.ofReal (1/d) * ENNReal.ofReal (z * min t z)) ∂PiNeg := by
              apply lintegral_mono_ae
              apply ae_restrict_of_forall_mem measurableSet_Ioc
              intro z hz
              have hz0 : 0 < z := hz.1
              have hz1 : z ≤ 1 := hz.2
              have hAz : d ≤ Aplus z := (hA z hz).1
              have hzmin : 0 < min t z := lt_min ht0 hz0
              have hnn : 0 ≤ z * min t z := le_of_lt (mul_pos hz0 hzmin)
              have hle : z * min t z / Aplus z ≤ (1/d) * (z * min t z) := by
                have h1 : z * min t z / Aplus z ≤ z * min t z / d :=
                  div_le_div_of_nonneg_left hnn hd hAz
                rwa [show z * min t z / d = (1/d) * (z * min t z) from by ring_nf] at h1
              calc ENNReal.ofReal (z * min t z / Aplus z)
                  ≤ ENNReal.ofReal ((1/d) * (z * min t z)) := ENNReal.ofReal_le_ofReal hle
                _ = ENNReal.ofReal (1/d) * ENNReal.ofReal (z * min t z) :=
                    ENNReal.ofReal_mul (div_nonneg zero_le_one hd.le)
          _ = ENNReal.ofReal (1/d) *
                (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hIntBound' :
          (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
            ≤ ENNReal.ofReal (1/d) * ((Kn:ENNReal) * ENNReal.ofReal t) := by
        rw [hIneg] at hIntBound
        exact hIntBound
      have halg : (C:ENNReal) * (ENNReal.ofReal (1/d) * ((Kn:ENNReal) * ENNReal.ofReal t))
          = ENNReal.ofReal (K * t) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_coe_nnreal (p := Kn)]
        rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ (Kn:ℝ) by positivity)]
        rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ (1:ℝ)/d by positivity)]
        rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ (C:ℝ) by positivity)]
        congr 1
        rw [hKdef]
        ring_nf
      have hchain : ENNReal.ofReal (Aminus t) ≤ ENNReal.ofReal (K * t) := by
        calc ENNReal.ofReal (Aminus t)
            ≤ (C:ENNReal) * (ENNReal.ofReal (1/d) * ((Kn:ENNReal) * ENNReal.ofReal t)) := by
              exact (hDown t ht).trans (mul_le_mul_right hIntBound' (C:ENNReal))
          _ = ENNReal.ofReal (K * t) := halg
      have hKt : 0 ≤ K * t := mul_nonneg hKnonneg ht0.le
      exact (ENNReal.ofReal_le_ofReal_iff hKt).mp hchain
    have hKne : K ≠ 0 := by
      intro hK0
      have ht : (1/2 : ℝ) ∈ Ioc 0 1 := by
        constructor <;> norm_num
      have hbad := hAmBound (1/2) ht
      have hpos : (0:ℝ) < Aminus (1/2) := (hA (1/2) ht).2
      rw [hK0, zero_mul] at hbad
      linarith
    have hKpos : 0 < K := lt_of_le_of_ne hKnonneg (Ne.symm hKne)
    have hcmp : (∫⁻ t in Ioc 0 1, ENNReal.ofReal (t / K) ∂PiPos)
        ≤ (∫⁻ t in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos) := by
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro t ht
      have ht0 : 0 < t := ht.1
      have hApos : 0 < Aminus t := (hA t ht).2
      have hb : Aminus t ≤ K * t := hAmBound t ht
      have hle : t / K ≤ t^2 / Aminus t := by
        rw [div_le_div_iff₀ hKpos hApos]
        nlinarith [hb, ht0]
      exact ENNReal.ofReal_le_ofReal hle
    have hleft : (∫⁻ t in Ioc 0 1, ENNReal.ofReal (t / K) ∂PiPos)
        = ENNReal.ofReal (1/K) * (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂PiPos) := by
      have hfun : (fun t : ℝ => ENNReal.ofReal (t / K))
          = fun t : ℝ => ENNReal.ofReal (1/K) * ENNReal.ofReal t := by
        funext t
        rw [show t / K = (1/K) * t from by
          rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]]
        rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hKpos.le)]
      rw [hfun]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hmain : ENNReal.ofReal (1/K) * (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂PiPos)
        ≤ (∫⁻ t in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos) := by
      rw [← hleft]
      exact hcmp
    have hIfin : (∫⁻ t in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro hItop
      have hcne : (c:ENNReal) ≠ 0 := by simpa using hc.ne'
      rw [hItop, ENNReal.mul_top hcne] at hUp
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hUp)
    have hKinv0 : ENNReal.ofReal (1/K) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hKpos))
    have hJne : (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂PiPos) ≠ ⊤ := by
      intro hJ
      rw [hJ, ENNReal.mul_top hKinv0] at hmain
      exact (not_lt_of_ge hmain) hIfin
    have hJfin : (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂PiPos) < ⊤ :=
      lt_top_iff_ne_top.mpr hJne
    have hPiFin : (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) < ⊤ := by
      refine lt_of_le_of_lt ?_ hJfin
      exact lintegral_mono' hDom le_rfl
    exact (ne_of_lt hPiFin) (hZero hB0)
  have hB1pos : 0 < B 1 := lt_of_le_of_ne zero_le (Ne.symm key)
  have hB1nn_ne : (B 1).toNNReal ≠ 0 :=
    ne_of_gt (ENNReal.toNNReal_pos hB1pos.ne' hBfin.ne)
  have hDcast : ((1 + Kn / (B 1).toNNReal : NNReal) : ENNReal)
      = 1 + (Kn:ENNReal) / B 1 := by
    rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_div hB1nn_ne,
      ENNReal.coe_toNNReal hBfin.ne]
  refine ⟨1 + Kn / (B 1).toNNReal, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le)
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    obtain ⟨hK1, hK2, hK3⟩ := hKernel t ht0 ht1
    have hBtDiv : ENNReal.ofReal t ≤ B t / B 1 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl key) (Or.inl hBfin.ne)]
      exact hK2
    have hstep : (Kn:ENNReal) * ENNReal.ofReal t ≤ ((Kn:ENNReal) / B 1) * B t := by
      calc (Kn:ENNReal) * ENNReal.ofReal t
          ≤ (Kn:ENNReal) * (B t / B 1) := by gcongr
        _ = (Kn:ENNReal) * ((B 1)⁻¹ * B t) := by rw [ENNReal.div_eq_inv_mul]
        _ = ((Kn:ENNReal) * (B 1)⁻¹) * B t := by rw [mul_assoc]
        _ = ((B 1)⁻¹ * (Kn:ENNReal)) * B t := by rw [mul_comm (Kn:ENNReal)]
        _ = ((Kn:ENNReal) / B 1) * B t := by rw [ENNReal.div_eq_inv_mul]
    calc (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiNeg)
        = B t + (Kn:ENNReal)*ENNReal.ofReal t := hK1
      _ ≤ B t + ((Kn:ENNReal)/B 1) * B t := by gcongr
      _ = (1 + (Kn:ENNReal)/B 1) * B t := by rw [add_mul, one_mul]
      _ = ((1 + Kn / (B 1).toNNReal : NNReal) : ENNReal) * B t := by rw [hDcast]
