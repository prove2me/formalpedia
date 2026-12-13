-- Prove2me | solution 1 for MindUploadingTheory.mut23_subspace_width_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T14:11:23.742921+00:00
-- url     : https://prove2.me/submissions/5d8e2a80-47d7-41fe-b71a-f8cbac1aab01

import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MindUploadingTheory MeasureTheory Set Filter
open scoped BigOperators
set_option maxHeartbeats 500000

private theorem p2m_head_vec {n k : ℕ} (hk : k < n) (W : Submodule ℝ (Fin n → ℝ))
    (hdim : Module.finrank ℝ W ≤ k) :
    ∃ v : Fin n → ℝ, (∑ i, (v i)^2) = 1 ∧
      (∀ i, k < i.val → v i = 0) ∧ ∀ z ∈ W, ∑ i, v i * z i = 0 := by
  classical
  let E (x : Fin (k+1) → ℝ) (i : Fin n) : ℝ :=
    if h : i.val < k+1 then x ⟨i.val,h⟩ else 0
  let b := Module.finBasis ℝ W
  let L : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    { toFun := fun x j => ∑ i : Fin n, E x i * (b j).val i
      map_add' := by
        intro x y; funext j
        simp only [Pi.add_apply, E]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp_all [Pi.add_apply, add_mul]
      map_smul' := by
        intro c x; funext j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, E]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp_all [Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hni : ¬Function.Injective L := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hh
    omega
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hni
  let v₀ := E (x-y)
  have hv₀ : ∃ i : Fin n, v₀ i ≠ 0 := by
    by_contra! H
    apply hne
    funext j
    have h := H ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk)⟩
    simpa only [v₀, E, dif_pos j.isLt, Pi.sub_apply, sub_eq_zero] using h
  obtain ⟨i₀, hi₀⟩ := hv₀
  let d : ℝ := Real.sqrt (∑ i, (v₀ i)^2)
  have hd : 0 < d := by
    apply Real.sqrt_pos.2
    exact (sq_pos_of_ne_zero hi₀).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (v₀ i))
      (Finset.mem_univ i₀))
  have hdsq : d^2 = ∑ i, (v₀ i)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let v : Fin n → ℝ := fun i => v₀ i / d
  have hnorm : (∑ i, (v i)^2) = 1 := by
    simp only [v, div_pow, ← Finset.sum_div, ← hdsq, div_self (pow_ne_zero 2 hd.ne')]
  refine ⟨v, hnorm, fun i hi => ?_, ?_⟩
  · have h : ¬i.val < k+1 := by omega
    simp only [v, v₀, E, dif_neg h, zero_div]
  · have hz : L (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    let G : W →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ i, v₀ i * z.val i
        map_add' := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c z
          simp only [RingHom.id_apply, smul_eq_mul, Submodule.coe_smul_of_tower, Pi.smul_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring }
    have hG : G = 0 := b.ext (fun j => congrFun hz j)
    intro z hz'
    have h := congrArg (fun F : W →ₗ[ℝ] ℝ => F ⟨z,hz'⟩) hG
    change (∑ i, v₀ i * z i) = 0 at h
    simp only [v, div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div]

private theorem p2m_exp_integral (lam t : ℝ) (hlam : 0 < lam) :
    (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t-s))) = (1-Real.exp (-lam*t))/lam := by
  let F := fun s : ℝ => Real.exp (-lam * (t-s)) / lam
  have hF (s : ℝ) : HasDerivAt F (Real.exp (-lam * (t-s))) s := by
    have h : HasDerivAt (fun u : ℝ => -lam * (t-u)) (-lam * (0-1)) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
    have hEq : Real.exp (-lam * (t-s)) * (-lam * (0-1)) / lam =
        Real.exp (-lam * (t-s)) := by
      field_simp [hlam.ne'] <;> ring
    simpa only [hEq, F] using h.exp.div_const lam
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    ((show Continuous fun s : ℝ => Real.exp (-lam*(t-s)) by fun_prop).intervalIntegrable _ _)]
  simp [F, sub_div]

private theorem p2m_size_bound {n : ℕ} (v w : Fin n → ℝ)
    (hv : (∑ i, (v i)^2) = 1) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) :
    MUT_ModalSize (fun i => C * w i * v i) ≤ C := by
  unfold MUT_ModalSize
  rw [Real.sqrt_le_left hC]
  calc
    _ ≤ ∑ i, C^2 * (v i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow, mul_pow, mul_assoc]
      gcongr
      nlinarith only [(hw i).1, (hw i).2, mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2)]
    _ = C^2 := by rw [← Finset.mul_sum, hv, mul_one]

theorem solution {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i)
    (hsort : Monotone rates) (k : ℕ) (hk : k < n) (A B t₀ T : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    (W : Submodule ℝ (Fin n → ℝ)) (hdim : Module.finrank ℝ W ≤ k) :
    ∃ a : Fin n → ℝ, ∃ u : ℝ → Fin n → ℝ, ∃ t : ℝ,
      MUT_ModalSize a ≤ A ∧ Continuous u ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, MUT_ModalSize (u s) ≤ B) ∧
      t ∈ Set.Icc t₀ T ∧
      ∀ z ∈ W, MUT_ModalRadius (rates ⟨k,hk⟩) A B t₀ T ≤
        MUT_ModalSize (MUT_ModalState rates a u t - z) := by
  obtain ⟨v, hv, hvSupp, hvOrtho⟩ := p2m_head_vec hk W hdim
  let lam := rates ⟨k,hk⟩
  have hlam : 0 < lam := hrates _
  have htchoose : ∃ t ∈ Icc t₀ T, MUT_ModalRadius lam A B t₀ T = MUT_ModalEnvelope lam A B t := by
    unfold MUT_ModalRadius
    rcases le_total (MUT_ModalEnvelope lam A B t₀) (MUT_ModalEnvelope lam A B T) with h | h
    · exact ⟨T, ⟨hT, le_rfl⟩, max_eq_right h⟩
    · exact ⟨t₀, ⟨le_rfl, hT⟩, max_eq_left h⟩
  obtain ⟨t, ht, hrad⟩ := htchoose
  have ht' : 0 ≤ t := ht₀.trans ht.1
  let w (s : ℝ) (i : Fin n) := Real.exp (min ((rates i - lam) * (t-s)) 0)
  have hw (s : ℝ) (i : Fin n) : 0 ≤ w s i ∧ w s i ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    exact (Real.exp_le_one_iff).2 (min_le_right _ _)
  let a := fun i => A * w 0 i * v i
  let u := fun s i => B * w s i * v i
  refine ⟨a, u, t, p2m_size_bound v (w 0) hv (hw 0) A hA, ?_,
    fun s _ => p2m_size_bound v (w s) hv (hw s) B hB, ht, ?_⟩
  · unfold u w
    fun_prop
  · have hw' (i : Fin n) (hi : i.val ≤ k) (s : ℝ) (hs : s ≤ t) :
        Real.exp (-rates i * (t-s)) * w s i = Real.exp (-lam * (t-s)) := by
      have hrate : rates i ≤ lam := hsort (show i ≤ ⟨k,hk⟩ from hi)
      unfold w
      rw [min_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrate) (sub_nonneg.mpr hs)),
        ← Real.exp_add]
      congr 1
      ring
    have hstate (i : Fin n) :
        MUT_ModalState rates a u t i = MUT_ModalEnvelope lam A B t * v i := by
      by_cases hi : i.val ≤ k
      · have h0 : Real.exp (-rates i * t) * w 0 i = Real.exp (-lam * t) := by
          simpa using hw' i hi 0 ht'
        have h1 : Real.exp (-rates i * t) * a i = A * Real.exp (-lam * t) * v i := by
          dsimp only [a]
          calc
            _ = A * (Real.exp (-rates i * t) * w 0 i) * v i := by ring
            _ = _ := by rw [h0]
        have hu' : (∫ s in (0 : ℝ)..t, Real.exp (-rates i * (t-s)) * u s i) =
            ∫ s in (0 : ℝ)..t, B * Real.exp (-lam * (t-s)) * v i := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht'] at hs
          dsimp only [u]
          calc
            _ = B * (Real.exp (-rates i * (t-s)) * w s i) * v i := by ring
            _ = _ := by rw [hw' i hi s hs.2]
        rw [MUT_ModalState, h1, hu', intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul, p2m_exp_integral lam t hlam, MUT_ModalEnvelope]
        ring
      · simp [MUT_ModalState, a, u, hvSupp i (Nat.lt_of_not_ge hi)]
    intro z hz
    let e := MUT_ModalEnvelope lam A B t
    have he : 0 ≤ e := add_nonneg (mul_nonneg hA (Real.exp_nonneg _))
      (mul_nonneg (div_nonneg hB hlam.le) (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht'))))
    rw [hrad]
    change e ≤ Real.sqrt (∑ i, (MUT_ModalState rates a u t i - z i)^2)
    apply Real.le_sqrt_of_sq_le
    simp only [hstate]
    have hsum : (∑ i, (e * v i - z i)^2) =
        e^2 + ∑ i, (z i)^2 := by
      calc
        _ = ∑ i, (e^2 * (v i)^2 - (2*e) * (v i * z i) + (z i)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hv, hvOrtho z hz, mul_zero, sub_zero, mul_one]
    rw [hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (z i))
