-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.proposition_5_2_G_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:44:31.195321+00:00
-- url     : https://prove2.me/submissions/374fdbb0-7ea1-4c45-b35d-e02af1b4996b

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model

open MeasureTheory Set Filter
open SmoothAmbEq.Gaussian

namespace GBnd

lemma young_z {w z r ε : ℝ} (hε : 0 < ε) :
    -2 * w * (z - r) ≤ ε * z ^ 2 + r ^ 2 + w ^ 2 * (1 / ε + 1) := by
  have h1 : -2 * w * z ≤ ε * z ^ 2 + w ^ 2 / ε := by
    have h0 : 0 ≤ (ε * z + w) ^ 2 / ε := by positivity
    have e : (ε * z + w) ^ 2 / ε = ε * z ^ 2 + 2 * w * z + w ^ 2 / ε := by field_simp; ring
    linarith
  have h2 : 2 * w * r ≤ w ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (w - r)]
  have e2 : w ^ 2 * (1 / ε + 1) = w ^ 2 / ε + w ^ 2 := by field_simp
  have e3 : -2 * w * (z - r) = -2 * w * z + 2 * w * r := by ring
  linarith

lemma pt {δ k e E p z r ε σ : ℝ} (hε : 0 < ε) (he0 : 0 ≤ e) (heE : e ≤ E) :
    -2 * δ * k * e * p * (z - r) + 2 * δ ^ 2 * k ^ 2 * e ^ 2 * p ^ 2 * σ ^ 2
      ≤ ε * z ^ 2 + r ^ 2 + δ ^ 2 * k ^ 2 * E ^ 2 * (1 / ε + 1 + 2 * σ ^ 2) * p ^ 2 := by
  have h := young_z (w := δ * k * e * p) (z := z) (r := r) hε
  have hw : (δ * k * e * p) ^ 2 ≤ δ ^ 2 * k ^ 2 * E ^ 2 * p ^ 2 := by
    have h2 : e ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ he0 heE 2
    have e1 : (δ * k * e * p) ^ 2 = (δ ^ 2 * k ^ 2 * p ^ 2) * e ^ 2 := by ring
    have e2 : δ ^ 2 * k ^ 2 * E ^ 2 * p ^ 2 = (δ ^ 2 * k ^ 2 * p ^ 2) * E ^ 2 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hc : (0 : ℝ) ≤ 1 / ε + 1 + 2 * σ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hw hc
  have e1 : -2 * δ * k * e * p * (z - r) + 2 * δ ^ 2 * k ^ 2 * e ^ 2 * p ^ 2 * σ ^ 2
      = -2 * (δ * k * e * p) * (z - r) + (δ * k * e * p) ^ 2 * (2 * σ ^ 2) := by ring
  have e2 : (δ * k * e * p) ^ 2 * (1 / ε + 1 + 2 * σ ^ 2)
      = (δ * k * e * p) ^ 2 * (1 / ε + 1) + (δ * k * e * p) ^ 2 * (2 * σ ^ 2) := by ring
  have e3 : δ ^ 2 * k ^ 2 * E ^ 2 * (1 / ε + 1 + 2 * σ ^ 2) * p ^ 2
      = δ ^ 2 * k ^ 2 * E ^ 2 * p ^ 2 * (1 / ε + 1 + 2 * σ ^ 2) := by ring
  rw [e1, e3]; linarith

lemma p_sq {p b L C : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hp : |p| ≤ C * (1 + |b| + Real.sqrt L)) : p ^ 2 ≤ 3 * C ^ 2 * (1 + b ^ 2 + L) := by
  have h0 : 0 ≤ |p| := abs_nonneg p
  have h1 : p ^ 2 ≤ (C * (1 + |b| + Real.sqrt L)) ^ 2 := by
    rw [← sq_abs p]; exact pow_le_pow_left₀ h0 hp 2
  have hs : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have hb : |b| ^ 2 = b ^ 2 := sq_abs b
  have h2 : (1 + |b| + Real.sqrt L) ^ 2 ≤ 3 * (1 + b ^ 2 + L) := by
    nlinarith [sq_nonneg (1 - |b|), sq_nonneg (1 - Real.sqrt L), sq_nonneg (|b| - Real.sqrt L)]
  have h3 : (C * (1 + |b| + Real.sqrt L)) ^ 2 = C ^ 2 * (1 + |b| + Real.sqrt L) ^ 2 := by ring
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
  nlinarith

lemma exp_split (x y : ℝ) : Real.exp (x + y) ≤ Real.exp (2 * x) + Real.exp (2 * y) := by
  have e1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [Real.exp_add, e1, e2]
  nlinarith [sq_nonneg (Real.exp x - Real.exp y), Real.exp_pos x, Real.exp_pos y]

lemma one_add_rpow_le {y c A : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (hcA : c ≤ A) :
    (1 + y) ^ c ≤ (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * y ^ A := by
  have hA : 0 ≤ A := hc.trans hcA
  have h1 : (1 + y) ^ c ≤ 1 + (1 + y) ^ A := by
    rcases le_total (1 + y) 1 with h | h
    · have := Real.rpow_le_one (by linarith) h hc
      linarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + y) A]
    · have := Real.rpow_le_rpow_of_exponent_le h hcA; linarith
  have h2 : (1 + y) ^ A ≤ (2 : ℝ) ^ A + (2 : ℝ) ^ A * y ^ A := by
    rcases le_total y 1 with h | h
    · have := Real.rpow_le_rpow (by linarith) (by linarith : 1 + y ≤ 2) hA
      have : 0 ≤ (2 : ℝ) ^ A * y ^ A := by positivity
      linarith
    · have h3 := Real.rpow_le_rpow (by linarith) (by linarith : 1 + y ≤ 2 * y) hA
      rw [Real.mul_rpow (by norm_num) hy] at h3
      have : 0 ≤ (2 : ℝ) ^ A := by positivity
      linarith
  linarith

lemma jensen_exp {t s a : ℝ} (hts : t < s) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t s)) :
    Real.exp (a * ∫ u in t..s, g u) ≤ 1 / (s - t) * ∫ u in t..s, Real.exp (a * (s - t) * g u) := by
  have hL : 0 < s - t := by linarith
  have hf : ContinuousOn (fun u => a * (s - t) * g u) (Icc t s) := continuousOn_const.mul hg
  have hint : IntegrableOn (fun u => a * (s - t) * g u) (Ioc t s) volume :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (Real.exp ∘ fun u => a * (s - t) * g u) (Ioc t s) volume :=
    ((Real.continuous_exp.comp_continuousOn hf).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hvol : volume (Ioc t s) = ENNReal.ofReal (s - t) := Real.volume_Ioc
  have hJ := convexOn_exp.map_set_average_le (μ := volume) (t := Ioc t s)
    (f := fun u => a * (s - t) * g u) Real.continuous_exp.continuousOn isClosed_univ
    (by rw [hvol]; simpa using hL) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall (fun _ => mem_univ _)) hint hint2
  have hvr : volume.real (Ioc t s) = s - t := by
    simp only [Measure.real, hvol, ENNReal.toReal_ofReal hL.le]
  simp only [setAverage_eq, smul_eq_mul, hvr] at hJ
  rw [intervalIntegral.integral_of_le hts.le, intervalIntegral.integral_of_le hts.le]
  have e : (s - t)⁻¹ * ∫ u in Ioc t s, a * (s - t) * g u = a * ∫ u in Ioc t s, g u := by
    rw [integral_const_mul]; field_simp
  rw [e] at hJ
  simpa [one_div] using hJ

theorem g_bound (M : Model) (δ ε Cπ : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hC : 0 ≤ Cπ) :
    ∃ C₃ > (0 : ℝ), ∃ C₄ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∀ t s : ℝ, 0 ≤ t → t < s → s ≤ M.T →
      ∀ z : ℝ, ∀ p b X : ℝ → ℝ, ContinuousOn b (Icc t s) → ContinuousOn X (Icc t s) →
      (∀ u ∈ Icc t s, |p u| ≤ Cπ * (1 + |b u| + Real.sqrt (Real.log (1 + |X u|)))) →
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₃ * Real.exp (ε * (s - t) * z ^ 2)
            * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + Real.log (1 + |X u|))) ∧
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₅ * (Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * ∫ u in t..s, b u ^ 2)
            + 1 / (s - t) * (∫ u in t..s, |X u| ^ (2 * C₄ * M.T)) + 1) := by
  set E := Real.exp (|M.r| * M.T) with hE
  set D := δ ^ 2 * M.k ^ 2 * E ^ 2 * (1 / ε + 1 + 2 * M.σ ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  set C₄ := 3 * D * Cπ ^ 2 + 1 with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set K := M.r ^ 2 + C₄ with hK
  have hK0 : 0 ≤ K := by positivity
  set C₃ := Real.exp (M.T * K) with hC₃
  set A := 2 * C₄ * M.T with hA
  have hA0 : 0 ≤ A := by have := M.hT; positivity
  refine ⟨C₃, Real.exp_pos _, C₄, hC₄0, C₃ * (1 + (2 : ℝ) ^ A), by positivity, ?_⟩
  intro t s ht0 hts hsT z p b X hb hX hp
  set f := fun u => -2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
      + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2 with hf
  set L := fun u => Real.log (1 + |X u|) with hLdef
  have hL0 : ∀ u, 0 ≤ L u := fun u => Real.log_nonneg (by linarith [abs_nonneg (X u)])
  have hLc : ContinuousOn L (Icc t s) :=
    (continuousOn_const.add hX.abs).log (fun u _ => (by positivity : (0:ℝ) < 1 + |X u|).ne')
  have hbc : ContinuousOn (fun u => b u ^ 2) (Icc t s) := hb.pow 2
  have hBL : ContinuousOn (fun u => b u ^ 2 + L u) (Icc t s) := hbc.add hLc
  set h := fun u => ε * z ^ 2 + K + C₄ * (b u ^ 2 + L u) with hh
  have hhc : ContinuousOn h (Icc t s) := continuousOn_const.add (continuousOn_const.mul hBL)
  have hfh : ∀ u ∈ Icc t s, f u ≤ h u := by
    intro u hu
    have he0 : 0 ≤ Real.exp (M.r * (M.T - u)) := (Real.exp_pos _).le
    have heE : Real.exp (M.r * (M.T - u)) ≤ E := by
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ M.T - u := by linarith [hu.2]
      have h2 : M.T - u ≤ M.T := by linarith [hu.1]
      calc M.r * (M.T - u) ≤ |M.r| * (M.T - u) := mul_le_mul_of_nonneg_right (le_abs_self _) h1
        _ ≤ |M.r| * M.T := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have e2 : Real.exp (2 * M.r * (M.T - u)) = Real.exp (M.r * (M.T - u)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h1 := pt (δ := δ) (k := M.k) (p := p u) (z := z) (r := M.r) (σ := M.σ) hε he0 heE
    have h2 := p_sq hC (hL0 u) (hp u hu)
    have h3 : D * p u ^ 2 ≤ C₄ * (1 + b u ^ 2 + L u) := by
      have := mul_le_mul_of_nonneg_left h2 hD0
      have h4 : 3 * D * Cπ ^ 2 ≤ C₄ := by linarith
      have h5 : 0 ≤ 1 + b u ^ 2 + L u := by have := hL0 u; positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 h5]
    simp only [hf, hh, e2]
    rw [← hD] at h1
    nlinarith
  have hint_le : (∫ u in t..s, f u) ≤ ∫ u in t..s, h u := by
    by_cases hfi : IntervalIntegrable f volume t s
    · exact intervalIntegral.integral_mono_on hts.le hfi (hhc.intervalIntegrable_of_Icc hts.le) hfh
    · rw [intervalIntegral.integral_undef hfi]
      refine intervalIntegral.integral_nonneg hts.le (fun u _ => ?_)
      have := hL0 u
      simp only [hh]; positivity
  have hBLi : IntervalIntegrable (fun u => b u ^ 2 + L u) volume t s := hBL.intervalIntegrable_of_Icc hts.le
  have hhint : (∫ u in t..s, h u) = (s - t) * (ε * z ^ 2 + K) + C₄ * ∫ u in t..s, (b u ^ 2 + L u) := by
    simp only [hh]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hBLi.const_mul C₄),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hTK : (s - t) * K ≤ M.T * K := mul_le_mul_of_nonneg_right (by linarith) hK0
  -- Part 1
  have part1 : Real.exp (∫ u in t..s, f u) ≤ C₃ * Real.exp (ε * (s - t) * z ^ 2)
      * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + L u)) := by
    calc Real.exp (∫ u in t..s, f u) ≤ Real.exp (∫ u in t..s, h u) := Real.exp_le_exp.mpr hint_le
      _ = Real.exp ((s - t) * K) * Real.exp (ε * (s - t) * z ^ 2)
            * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + L u)) := by
          rw [hhint, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hTK) (Real.exp_pos _).le
  refine ⟨part1, ?_⟩
  -- Part 2
  set Ib := ∫ u in t..s, b u ^ 2 with hIb
  set IL := ∫ u in t..s, L u with hIL
  have hsplit : (∫ u in t..s, (b u ^ 2 + L u)) = Ib + IL :=
    intervalIntegral.integral_add (hbc.intervalIntegrable_of_Icc hts.le)
      (hLc.intervalIntegrable_of_Icc hts.le)
  have hsp := exp_split (ε * (s - t) * z ^ 2 + C₄ * Ib) (C₄ * IL)
  have e1 : Real.exp (ε * (s - t) * z ^ 2) * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + L u))
      = Real.exp (ε * (s - t) * z ^ 2 + C₄ * Ib + C₄ * IL) := by
    rw [hsplit, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * (ε * (s - t) * z ^ 2 + C₄ * Ib))
      = Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * Ib) := by
    rw [← Real.exp_add]; ring_nf
  -- Jensen
  have hJ := jensen_exp (a := 2 * C₄) hts hLc
  set c := 2 * C₄ * (s - t) with hc
  have hc0 : 0 ≤ c := by have : 0 < s - t := by linarith
                         positivity
  have hcA : c ≤ A := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp : ∀ u, Real.exp (c * L u) = (1 + |X u|) ^ c := by
    intro u
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  simp only [hexp] at hJ
  have hXA : ContinuousOn (fun u => |X u| ^ A) (Icc t s) :=
    hX.abs.rpow_const (fun _ _ => Or.inr hA0)
  have hXc : ContinuousOn (fun u => (1 + |X u|) ^ c) (Icc t s) :=
    (continuousOn_const.add hX.abs).rpow_const (fun _ _ => Or.inr hc0)
  have hmono : (∫ u in t..s, (1 + |X u|) ^ c)
      ≤ ∫ u in t..s, ((1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * |X u| ^ A) :=
    intervalIntegral.integral_mono_on hts.le (hXc.intervalIntegrable_of_Icc hts.le)
      ((continuousOn_const.add (continuousOn_const.mul hXA)).intervalIntegrable_of_Icc hts.le)
      (fun u _ => one_add_rpow_le (abs_nonneg _) hc0 hcA)
  have hR : (∫ u in t..s, ((1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * |X u| ^ A))
      = (s - t) * (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * ∫ u in t..s, |X u| ^ A := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hXA.intervalIntegrable_of_Icc hts.le).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hst : 0 < s - t := by linarith
  have hQ0 : 0 ≤ 1 / (s - t) * ∫ u in t..s, |X u| ^ A :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hts.le
      (fun u _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hJ2 : Real.exp (2 * C₄ * IL)
      ≤ (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * (1 / (s - t) * ∫ u in t..s, |X u| ^ A) := by
    have h1 : 1 / (s - t) * (∫ u in t..s, (1 + |X u|) ^ c)
        ≤ 1 / (s - t) * ((s - t) * (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * ∫ u in t..s, |X u| ^ A) :=
      mul_le_mul_of_nonneg_left (hR ▸ hmono) (by positivity)
    have e : 1 / (s - t) * ((s - t) * (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * ∫ u in t..s, |X u| ^ A)
        = (1 + (2 : ℝ) ^ A) + (2 : ℝ) ^ A * (1 / (s - t) * ∫ u in t..s, |X u| ^ A) := by
      field_simp
    have e3 : 2 * (C₄ * IL) = 2 * C₄ * IL := by ring
    linarith [hJ]
  have e3 : Real.exp (2 * (C₄ * IL)) = Real.exp (2 * C₄ * IL) := by ring_nf
  have hP0 : 0 ≤ Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * Ib) := by positivity
  have h2A : 0 ≤ (2 : ℝ) ^ A := by positivity
  have hfin : Real.exp (ε * (s - t) * z ^ 2) * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + L u))
      ≤ (1 + (2 : ℝ) ^ A) * (Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * Ib)
          + 1 / (s - t) * (∫ u in t..s, |X u| ^ A) + 1) := by
    rw [e1]
    have h1 := hsp
    rw [e2, e3] at h1
    generalize Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * Ib) = P at h1 hP0 ⊢
    generalize 1 / (s - t) * (∫ u in t..s, |X u| ^ A) = Q at hJ2 hQ0 ⊢
    generalize (2 : ℝ) ^ A = a at hJ2 h2A ⊢
    have k1 : 0 ≤ a * P := mul_nonneg h2A hP0
    have k2 : (1 + a) * (P + Q + 1) = P + a * P + Q + a * Q + 1 + a := by ring
    linarith
  calc Real.exp (∫ u in t..s, f u)
      ≤ C₃ * (Real.exp (ε * (s - t) * z ^ 2) * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + L u))) := by
        rw [← mul_assoc]; exact part1
    _ ≤ C₃ * ((1 + (2 : ℝ) ^ A) * (Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * Ib)
          + 1 / (s - t) * (∫ u in t..s, |X u| ^ A) + 1)) :=
        mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le
    _ = _ := by ring

end GBnd

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (δ ε Cπ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hC : 0 ≤ Cπ) :
    ∃ C₃ > (0 : ℝ), ∃ C₄ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∀ t s : ℝ, 0 ≤ t → t < s → s ≤ M.T →
      ∀ z : ℝ, ∀ p b X : ℝ → ℝ, ContinuousOn b (Icc t s) → ContinuousOn X (Icc t s) →
      (∀ u ∈ Icc t s, |p u| ≤ Cπ * (1 + |b u| + Real.sqrt (Real.log (1 + |X u|)))) →
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₃ * Real.exp (ε * (s - t) * z ^ 2)
            * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + Real.log (1 + |X u|))) ∧
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₅ * (Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * ∫ u in t..s, b u ^ 2)
            + 1 / (s - t) * (∫ u in t..s, |X u| ^ (2 * C₄ * M.T)) + 1) :=
  GBnd.g_bound M δ ε Cπ hδ hε hC
