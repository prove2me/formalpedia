-- Prove2me | solution 1 for MindUploadingTheory.mut23_exact_required_spatial_dimension
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T06:39:28.597301+00:00
-- url     : https://prove2.me/submissions/0f8c1326-ab4b-4cfa-89cb-850f22d6ffc8

import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
open scoped BigOperators
open MeasureTheory Set Filter
open MindUploadingTheory

namespace P2MModal

lemma env_eq (A B r t : ℝ) (hr : 0 < r) :
    MUT_ModalEnvelope r A B t = B / r + (A - B / r) * Real.exp (-r * t) := by
  unfold MUT_ModalEnvelope; ring

lemma gdec {r r' t : ℝ} (hr : 0 < r) (hrr : r ≤ r') (ht : 0 ≤ t) :
    (1 - Real.exp (-r' * t)) / r' ≤ (1 - Real.exp (-r * t)) / r := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0; simp
  · have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
      have := convexOn_exp.comp_linearMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      simpa [Function.comp_def] using this
    have hs := hconv.secant_mono (a := 0) (x := r * t) (y := r' * t) (mem_univ _) (mem_univ _)
      (mem_univ _) (by positivity) (by positivity) (by nlinarith)
    simp only [neg_zero, Real.exp_zero, sub_zero] at hs
    have e1 : Real.exp (-(r * t)) = Real.exp (-r * t) := by ring_nf
    have e2 : Real.exp (-(r' * t)) = Real.exp (-r' * t) := by ring_nf
    rw [e1, e2] at hs
    have h1 : (1 - Real.exp (-r' * t)) / r' = t * ((1 - Real.exp (-r' * t)) / (r' * t)) := by
      field_simp
    have h2 : (1 - Real.exp (-r * t)) / r = t * ((1 - Real.exp (-r * t)) / (r * t)) := by
      field_simp
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_left _ ht
    have : (1 - Real.exp (-r' * t)) / (r' * t) = (Real.exp (-r' * t) - 1) / (r' * t) * (-1) := by
      field_simp; ring
    have h3 : (1 - Real.exp (-r * t)) / (r * t) = (Real.exp (-r * t) - 1) / (r * t) * (-1) := by
      field_simp; ring
    rw [this, h3]
    nlinarith [hs]

lemma env_anti {A B r r' t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hrr : r ≤ r')
    (ht : 0 ≤ t) : MUT_ModalEnvelope r' A B t ≤ MUT_ModalEnvelope r A B t := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  unfold MUT_ModalEnvelope
  have h1 : Real.exp (-r' * t) ≤ Real.exp (-r * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 := gdec hr hrr ht
  have h3 : B / r' * (1 - Real.exp (-r' * t)) = B * ((1 - Real.exp (-r' * t)) / r') := by ring
  have h4 : B / r * (1 - Real.exp (-r * t)) = B * ((1 - Real.exp (-r * t)) / r) := by ring
  rw [h3, h4]
  nlinarith [mul_le_mul_of_nonneg_left h2 hB, mul_le_mul_of_nonneg_left h1 hA]

lemma env_le_max {A B r t₀ T t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc t₀ T) :
    MUT_ModalEnvelope r A B t ≤ MUT_ModalRadius r A B t₀ T := by
  unfold MUT_ModalRadius
  rw [env_eq A B r t hr, env_eq A B r t₀ hr, env_eq A B r T hr]
  by_cases hc : 0 ≤ A - B / r
  · refine le_trans ?_ (le_max_left _ _)
    have : Real.exp (-r * t) ≤ Real.exp (-r * t₀) := Real.exp_le_exp.mpr (by nlinarith [ht.1])
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have : Real.exp (-r * T) ≤ Real.exp (-r * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hc' : A - B / r < 0 := not_le.mp hc
    nlinarith


lemma radius_anti {n : ℕ} {rates : Fin n → ℝ} (hrates : ∀ i, 0 < rates i) (hsort : Monotone rates)
    {A B t₀ T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    {i j : Fin n} (hij : i ≤ j) :
    MUT_ModalRadius (rates j) A B t₀ T ≤ MUT_ModalRadius (rates i) A B t₀ T := by
  unfold MUT_ModalRadius
  exact max_le_max (env_anti hA hB (hrates i) (hsort hij) ht₀)
    (env_anti hA hB (hrates i) (hsort hij) (le_trans ht₀ hT))

lemma downclosed_eq {n : ℕ} (S : Set (Fin n)) (hS : ∀ i j : Fin n, i ∈ S → j ≤ i → j ∈ S) :
    S = {i : Fin n | i.val < S.ncard} := by
  ext i
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hi
    have hsub : {j : Fin n | j ≤ i} ⊆ S := fun j hj => hS i j hi hj
    have hc : ({j : Fin n | j ≤ i}).ncard ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have : ({j : Fin n | j ≤ i}).ncard = i.val + 1 := by
      have : {j : Fin n | j ≤ i} = ↑(Finset.Iic i) := by ext; simp
      rw [this, Set.ncard_coe_finset]; simp
    omega
  · intro hi
    by_contra hni
    have hsub : S ⊆ {j : Fin n | j < i} := by
      intro j hj
      by_contra hji
      have : i ≤ j := not_lt.mp hji
      exact hni (hS j i hj this)
    have hc : S.ncard ≤ ({j : Fin n | j < i}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have : ({j : Fin n | j < i}).ncard = i.val := by
      have : {j : Fin n | j < i} = ↑(Finset.Iio i) := by ext; simp
      rw [this, Set.ncard_coe_finset]; simp
    omega

lemma head_finrank (n k : ℕ) (hk : k ≤ n) : Module.finrank ℝ (MUT_HeadSpace n k) = k := by
  have hset : {x : Fin n → ℝ | ∃ i : Fin n, i.val < k ∧ x = Pi.single i 1} =
      Set.range (fun i : {i : Fin n // i.val < k} => (Pi.single i.1 (1:ℝ) : Fin n → ℝ)) := by
    ext x; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  unfold MUT_HeadSpace
  rw [hset]
  have hli : LinearIndependent ℝ (fun i : {i : Fin n // i.val < k} => (Pi.single i.1 (1:ℝ) : Fin n → ℝ)) :=
    by
      have hb : LinearIndependent ℝ (fun i : Fin n => (Pi.single i (1:ℝ) : Fin n → ℝ)) := by
        have := (Pi.basisFun ℝ (Fin n)).linearIndependent
        have e : (⇑(Pi.basisFun ℝ (Fin n))) = fun i : Fin n => (Pi.single i (1:ℝ) : Fin n → ℝ) :=
          funext fun i => by simp [Pi.basisFun_apply]
        rwa [e] at this
      exact hb.comp (fun i : {i : Fin n // i.val < k} => i.1) Subtype.val_injective
  rw [finrank_span_eq_card hli]
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
    have := Fin.card_filter_val_lt (n := n) (m := k)
    rw [min_eq_right hk] at this
    exact this
  exact this


lemma exp_integral {ρ t : ℝ} (hρ : 0 < ρ) :
    ∫ s in (0:ℝ)..t, Real.exp (-ρ * (t - s)) = (1 - Real.exp (-ρ * t)) / ρ := by
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun s => Real.exp (-ρ * (t - s)) / ρ)
      (Real.exp (-ρ * (t - s))) s := by
    intro s _
    have h0 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id' s
    have h1 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using HasDerivAt.const_sub t h0
    have h2 : HasDerivAt (fun s : ℝ => -ρ * (t - s)) (-ρ * (-1)) s := HasDerivAt.const_mul (-ρ) h1
    have h3 := HasDerivAt.div_const (HasDerivAt.exp h2) ρ
    have e : Real.exp (-ρ * (t - s)) * (-ρ * -1) / ρ = Real.exp (-ρ * (t - s)) := by
      field_simp
    rw [e] at h3
    exact h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => -ρ * (t - s))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring


lemma cs_tail {n : ℕ} (y e v : Fin n → ℝ) (E V : ℝ) (hE : 0 ≤ E)
    (hye : ∀ i, y i ≠ 0 → |e i| ≤ E) (hv : MUT_ModalSize v ≤ V) :
    ∑ i, y i * (e i * v i) ≤ MUT_ModalSize y * (E * V) := by
  have h1 : ∑ i, y i * (e i * v i) ≤ ∑ i, |y i| * (E * |v i|) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hy : y i = 0
    · simp [hy]
    · have hei := hye i hy
      calc y i * (e i * v i) ≤ |y i * (e i * v i)| := le_abs_self _
        _ = |y i| * (|e i| * |v i|) := by rw [abs_mul, abs_mul]
        _ ≤ |y i| * (E * |v i|) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right hei (abs_nonneg _)
  have h2 : ∑ i, |y i| * (E * |v i|) = E * ∑ i, |y i| * |v i| := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have h3 : ∑ i, |y i| * |v i| ≤ Real.sqrt (∑ i, |y i|^2) * Real.sqrt (∑ i, |v i|^2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  simp only [sq_abs] at h3
  have hy0 : 0 ≤ MUT_ModalSize y := Real.sqrt_nonneg _
  have hv0 : 0 ≤ MUT_ModalSize v := Real.sqrt_nonneg _
  unfold MUT_ModalSize at hy0 hv0 hv ⊢
  calc ∑ i, y i * (e i * v i) ≤ E * ∑ i, |y i| * |v i| := h1.trans h2.le
    _ ≤ E * (Real.sqrt (∑ i, (y i)^2) * Real.sqrt (∑ i, (v i)^2)) :=
        mul_le_mul_of_nonneg_left h3 hE
    _ ≤ E * (Real.sqrt (∑ i, (y i)^2) * V) := by
        apply mul_le_mul_of_nonneg_left _ hE
        exact mul_le_mul_of_nonneg_left hv hy0
    _ = Real.sqrt (∑ i, (y i)^2) * (E * V) := by ring


lemma tail_bound {n : ℕ} (rates : Fin n → ℝ)
    (A B T t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρi : ∀ i : Fin n, k ≤ i.val → ρ ≤ rates i)
    (a : Fin n → ℝ) (ha : MUT_ModalSize a ≤ A) (u : ℝ → Fin n → ℝ) (hu : Continuous u)
    (hub : ∀ s ∈ Set.Icc (0:ℝ) T, MUT_ModalSize (u s) ≤ B) :
    MUT_ModalSize (fun i : Fin n => if i.val < k then 0 else MUT_ModalState rates a u t i)
      ≤ MUT_ModalEnvelope ρ A B t := by
  set x := MUT_ModalState rates a u t with hx
  set y : Fin n → ℝ := fun i => if i.val < k then 0 else x i with hy
  have hytail : ∀ i, y i ≠ 0 → k ≤ i.val := by
    intro i hi; by_contra h; push_neg at h; apply hi; simp [hy, h]
  have hN0 : 0 ≤ MUT_ModalSize y := Real.sqrt_nonneg _
  set N := MUT_ModalSize y with hNdef
  have hNsq : N * N = ∑ i, y i * x i := by
    have : N * N = ∑ i, (y i)^2 := by
      rw [hNdef]; unfold MUT_ModalSize
      exact Real.mul_self_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    rw [this]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : i.val < k <;> simp [hy, h, sq]
  have hdecomp : ∑ i, y i * x i = ∑ i, y i * (Real.exp (-(rates i) * t) * a i) +
      ∑ i, y i * ∫ s in (0:ℝ)..t, Real.exp (-(rates i) * (t - s)) * u s i := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    simp only [hx, MUT_ModalState]; ring
  have hT1 : ∑ i, y i * (Real.exp (-(rates i) * t) * a i) ≤ N * (Real.exp (-ρ * t) * A) := by
    apply cs_tail y (fun i => Real.exp (-(rates i) * t)) a (Real.exp (-ρ*t)) A (Real.exp_pos _).le
    · intro i hi
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have := hρi i (hytail i hi)
      nlinarith
    · exact ha
  have hcont : ∀ i, Continuous (fun s : ℝ => Real.exp (-(rates i) * (t - s)) * u s i) := by
    intro i
    have : Continuous (fun s => u s i) := (continuous_apply i).comp hu
    fun_prop
  have hT2eq : ∑ i, y i * ∫ s in (0:ℝ)..t, Real.exp (-(rates i) * (t - s)) * u s i =
      ∫ s in (0:ℝ)..t, ∑ i, y i * (Real.exp (-(rates i) * (t - s)) * u s i) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro i _
      rw [intervalIntegral.integral_const_mul]
    · intro i _
      exact ((continuous_const.mul (hcont i))).intervalIntegrable _ _
  have hT2 : ∫ s in (0:ℝ)..t, ∑ i, y i * (Real.exp (-(rates i) * (t - s)) * u s i) ≤
      ∫ s in (0:ℝ)..t, N * (Real.exp (-ρ * (t - s)) * B) := by
    apply intervalIntegral.integral_mono_on ht0
    · apply Continuous.intervalIntegrable
      exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hcont i))
    · apply Continuous.intervalIntegrable; fun_prop
    · intro s hs
      apply cs_tail y (fun i => Real.exp (-(rates i) * (t - s))) (u s) (Real.exp (-ρ*(t-s))) B
        (Real.exp_pos _).le
      · intro i hi
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have := hρi i (hytail i hi)
        nlinarith [hs.1, hs.2]
      · exact hub s ⟨hs.1, hs.2.trans htT⟩
  have hint : ∫ s in (0:ℝ)..t, N * (Real.exp (-ρ * (t - s)) * B)
      = N * B * ((1 - Real.exp (-ρ*t))/ρ) := by
    have : ∀ s : ℝ, N * (Real.exp (-ρ * (t - s)) * B) = (N * B) * Real.exp (-ρ * (t - s)) :=
      fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, exp_integral hρ]
  have hsum : N * N ≤ N * MUT_ModalEnvelope ρ A B t := by
    rw [hNsq, hdecomp, hT2eq]
    unfold MUT_ModalEnvelope
    calc _ ≤ N * (Real.exp (-ρ * t) * A) + N * B * ((1 - Real.exp (-ρ*t))/ρ) :=
          add_le_add hT1 (hT2.trans hint.le)
      _ = _ := by ring
  have henv0 : 0 ≤ MUT_ModalEnvelope ρ A B t := by
    unfold MUT_ModalEnvelope
    have h1 : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 ≤ B / ρ * (1 - Real.exp (-ρ*t)) := mul_nonneg (div_nonneg hB hρ.le) (by linarith)
    have h3 : 0 ≤ A * Real.exp (-ρ * t) := mul_nonneg hA (Real.exp_pos _).le
    linarith
  by_cases hN : N = 0
  · rw [hN]; exact henv0
  · exact le_of_mul_le_mul_left hsum (lt_of_le_of_ne hN0 (Ne.symm hN))


lemma proj_mem {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    (fun i : Fin n => if i.val < k then x i else 0) ∈ MUT_HeadSpace n k := by
  have h : (fun i : Fin n => if i.val < k then x i else 0) =
      ∑ i : Fin n, Pi.single i ((fun i : Fin n => if i.val < k then x i else 0) i) :=
    (Finset.univ_sum_single _).symm
  rw [h]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < k
  · have : Pi.single i ((fun i : Fin n => if i.val < k then x i else 0) i)
        = (x i) • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [Pi.single_apply, hj]
    rw [this]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨i, hi, rfl⟩
  · simp [hi]

lemma S_eq {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i) (hsort : Monotone rates)
    {A B t₀ T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (ε : ℝ) :
    {i : Fin n | ε < MUT_ModalRadius (rates i) A B t₀ T} =
      {i : Fin n | i.val < MUT_RequiredModalDimension rates A B t₀ T ε} := by
  unfold MUT_RequiredModalDimension
  exact downclosed_eq _ (fun i j hi hji =>
    lt_of_lt_of_le hi (radius_anti hrates hsort hA hB ht₀ hT hji))

lemma accuracy_head {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i)
    (hsort : Monotone rates)
    (A B t₀ T ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (hε : 0 ≤ ε)
    (k : ℕ) (hk : k = MUT_RequiredModalDimension rates A B t₀ T ε) :
    MUT_ModalAccuracy rates A B t₀ T ε (MUT_HeadSpace n k) := by
  intro a ha u hu hub t ht
  refine ⟨fun i => if i.val < k then MUT_ModalState rates a u t i else 0, proj_mem k _, ?_⟩
  have hsub : MUT_ModalState rates a u t -
      (fun i : Fin n => if i.val < k then MUT_ModalState rates a u t i else 0) =
      fun i : Fin n => if i.val < k then 0 else MUT_ModalState rates a u t i := by
    ext i; by_cases h : i.val < k <;> simp [h]
  rw [hsub]
  by_cases hkn : k < n
  · have hρi : ∀ i : Fin n, k ≤ i.val → rates ⟨k, hkn⟩ ≤ rates i :=
      fun i hi => hsort (show (⟨k, hkn⟩ : Fin n) ≤ i from hi)
    have h0 := tail_bound rates A B T t hA hB (ht₀.trans ht.1) ht.2 k (rates ⟨k, hkn⟩)
      (hrates _) hρi a ha u hu hub
    refine h0.trans ?_
    have h1 := env_le_max (A := A) (B := B) (hrates ⟨k, hkn⟩) ht
    have hmem : (⟨k, hkn⟩ : Fin n) ∉
        {i : Fin n | ε < MUT_ModalRadius (rates i) A B t₀ T} := by
      rw [S_eq rates hrates hsort hA hB ht₀ hT ε, ← hk]
      simp
    have h2 : MUT_ModalRadius (rates ⟨k, hkn⟩) A B t₀ T ≤ ε := by
      simpa using hmem
    linarith
  · have hz : (fun i : Fin n => if i.val < k then (0:ℝ) else MUT_ModalState rates a u t i) = 0 := by
      ext i
      have := i.isLt
      simp [show i.val < k by omega]
    rw [hz]
    unfold MUT_ModalSize
    simpa using hε


lemma head_vanish {n : ℕ} (k : ℕ) (y : Fin n → ℝ) (hy : y ∈ MUT_HeadSpace n k) :
    ∀ i : Fin n, k ≤ i.val → y i = 0 := by
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | ∀ i : Fin n, k ≤ i.val → x i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hle : MUT_HeadSpace n k ≤ V := by
    unfold MUT_HeadSpace
    apply Submodule.span_le.mpr
    rintro x ⟨j, hj, rfl⟩ i hi
    have : i ≠ j := by
      intro h; subst h; omega
    simp [Pi.single_apply, this]
  exact hle hy

lemma exists_orth {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (k : ℕ) (hk : k ≤ n)
    (hW : Module.finrank ℝ W < k) :
    ∃ y ∈ MUT_HeadSpace n k, y ≠ 0 ∧ ∀ z ∈ W, ∑ i, y i * z i = 0 := by
  classical
  let Bl : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun y z => y ⬝ᵥ z)
    (fun m1 m2 n => add_dotProduct _ _ _) (fun c m n => smul_dotProduct _ _ _)
    (fun m n1 n2 => dotProduct_add _ _ _) (fun c m n => dotProduct_smul _ _ _)
  let Φ := LinearMap.domRestrict₁₂ Bl (MUT_HeadSpace n k) W
  have hlt : Module.finrank ℝ (W →ₗ[ℝ] ℝ) < Module.finrank ℝ (MUT_HeadSpace n k) := by
    rw [Module.finrank_linearMap_self, head_finrank n k hk]; exact hW
  have hne := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨y.1, y.2, fun h => hy0 (Subtype.ext h), ?_⟩
  intro z hz
  have h1 : Φ y = 0 := hy
  have h2 : Φ y ⟨z, hz⟩ = 0 := by rw [h1]; rfl
  have h3 : Φ y ⟨z, hz⟩ = y.1 ⬝ᵥ z := rfl
  rw [h3] at h2
  simpa [dotProduct] using h2

lemma state_const {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i) (A B t : ℝ)
    (v : Fin n → ℝ) :
    MUT_ModalState rates (fun i => A * v i) (fun _ i => B * v i) t =
      fun i => MUT_ModalEnvelope (rates i) A B t * v i := by
  ext i
  unfold MUT_ModalState MUT_ModalEnvelope
  simp only [intervalIntegral.integral_mul_const, exp_integral (hrates i)]
  ring


lemma req_le_n {n : ℕ} (rates : Fin n → ℝ) (A B t₀ T ε : ℝ) :
    MUT_RequiredModalDimension rates A B t₀ T ε ≤ n := by
  have h : MUT_RequiredModalDimension rates A B t₀ T ε ≤ (Set.univ : Set (Fin n)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h

lemma modalsize_scaled {n : ℕ} (w : Fin n → ℝ) (L A : ℝ) (hL : 0 < L)
    (hQ : ∑ i, (w i)^2 = L^2) (hA : 0 ≤ A) :
    MUT_ModalSize (fun i => A * (w i / L)) = A := by
  unfold MUT_ModalSize
  have h : ∑ i, (A * (w i / L))^2 = A^2 := by
    have h1 : ∀ i, (A * (w i / L))^2 = A^2 * (w i)^2 / L^2 := by
      intro i; field_simp
    simp_rw [h1]
    rw [← Finset.sum_div, ← Finset.mul_sum, hQ]
    field_simp
  rw [h]; exact Real.sqrt_sq hA

lemma lower_bound {n : ℕ} (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i)
    (hsort : Monotone rates)
    (A B t₀ T ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (hε : 0 ≤ ε)
    (W : Submodule ℝ (Fin n → ℝ))
    (hW : Module.finrank ℝ W < MUT_RequiredModalDimension rates A B t₀ T ε)
    (hacc : MUT_ModalAccuracy rates A B t₀ T ε W) : False := by
  classical
  set k := MUT_RequiredModalDimension rates A B t₀ T ε with hk
  have hkn : k ≤ n := by
    have h : k ≤ (Set.univ : Set (Fin n)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hW
  have hm : k - 1 < n := by omega
  let im : Fin n := ⟨k - 1, hm⟩
  have him : ε < MUT_ModalRadius (rates im) A B t₀ T := by
    have : im ∈ {i : Fin n | ε < MUT_ModalRadius (rates i) A B t₀ T} := by
      rw [S_eq rates hrates hsort hA hB ht₀ hT ε]; show k - 1 < k; omega
    exact this
  obtain ⟨t', ht', hεt⟩ : ∃ t' ∈ Set.Icc t₀ T, ε < MUT_ModalEnvelope (rates im) A B t' := by
    unfold MUT_ModalRadius at him
    rcases lt_max_iff.mp him with h | h
    · exact ⟨t₀, ⟨le_rfl, hT⟩, h⟩
    · exact ⟨T, ⟨hT, le_rfl⟩, h⟩
  have ht'0 : 0 ≤ t' := ht₀.trans ht'.1
  set c : Fin n → ℝ := fun i => MUT_ModalEnvelope (rates i) A B t' with hc
  have hchead : ∀ i : Fin n, i.val < k → ε < c i := by
    intro i hi
    have hle : i ≤ im := by show i.val ≤ k - 1; omega
    exact lt_of_lt_of_le hεt (env_anti hA hB (hrates i) (hsort hle) ht'0)
  obtain ⟨y, hyH, hy0, hyW⟩ := exists_orth W k hkn hW
  have hyv := head_vanish k y hyH
  set w : Fin n → ℝ := fun i => y i / c i with hw
  have hcw : ∀ i, c i * w i = y i := by
    intro i
    by_cases hi : i.val < k
    · have : c i ≠ 0 := ne_of_gt (lt_of_le_of_lt hε (hchead i hi))
      simp only [hw]; field_simp
    · have := hyv i (by omega); simp [hw, this]
  have hyne : ∃ i0, y i0 ≠ 0 := by
    by_contra h; push_neg at h; exact hy0 (funext h)
  obtain ⟨i0, hi0⟩ := hyne
  have hi0k : i0.val < k := by
    by_contra h; exact hi0 (hyv i0 (by omega))
  have hw0 : w i0 ≠ 0 := by
    intro h; have := hcw i0; rw [h, mul_zero] at this; exact hi0 this.symm
  set P := ∑ i, (y i)^2 with hP
  set Q := ∑ i, (w i)^2 with hQ
  have hPpos : 0 < P :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, by positivity⟩
  have hQpos : 0 < Q :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, by positivity⟩
  have S1 : Q * ε^2 < P := by
    rw [hQ, Finset.sum_mul]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i.val < k
      · have hεc : ε ≤ c i := (hchead i hi).le
        have h2 : ε^2 ≤ (c i)^2 := pow_le_pow_left₀ hε hεc 2
        calc (w i)^2 * ε^2 ≤ (w i)^2 * (c i)^2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = (c i * w i)^2 := by ring
          _ = (y i)^2 := by rw [hcw i]
      · have := hyv i (by omega)
        simp [hw, this]
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      have hεc : ε < c i0 := hchead i0 hi0k
      have h2 : ε^2 < (c i0)^2 := pow_lt_pow_left₀ hεc hε (by norm_num)
      calc (w i0)^2 * ε^2 < (w i0)^2 * (c i0)^2 :=
            mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (c i0 * w i0)^2 := by ring
        _ = (y i0)^2 := by rw [hcw i0]
  set L := Real.sqrt Q with hL
  have hLpos : 0 < L := Real.sqrt_pos.mpr hQpos
  have hL2 : L^2 = Q := Real.sq_sqrt hQpos.le
  have hQL : ∑ i, (w i)^2 = L^2 := by rw [hL2]
  have ha : MUT_ModalSize (fun i => A * (w i / L)) ≤ A :=
    (modalsize_scaled w L A hLpos hQL hA).le
  have hu : Continuous (fun _ : ℝ => fun i : Fin n => B * (w i / L)) := continuous_const
  have hub : ∀ s ∈ Set.Icc (0:ℝ) T, MUT_ModalSize ((fun _ : ℝ => fun i : Fin n => B * (w i / L)) s) ≤ B :=
    fun s _ => (modalsize_scaled w L B hLpos hQL hB).le
  obtain ⟨z, hzW, hzle⟩ := hacc _ ha _ hu hub t' ht'
  rw [state_const rates hrates A B t' (fun i => w i / L)] at hzle
  have hx : ∀ i, MUT_ModalEnvelope (rates i) A B t' * (w i / L) = y i / L := by
    intro i
    have := hcw i
    simp only [hc] at this
    rw [← this]; ring
  have hsq : ∑ i, (y i / L - z i)^2 ≤ ε^2 := by
    unfold MUT_ModalSize at hzle
    have hs := (Real.sqrt_le_iff.mp hzle).2
    have heq : ∀ i, (MUT_ModalEnvelope (rates i) A B t' * (w i / L) - z i)^2
        = (y i / L - z i)^2 := fun i => by rw [hx i]
    simp only [Pi.sub_apply] at hs
    simp only [heq] at hs
    exact hs
  have hexp : ∑ i, (y i / L - z i)^2 = P / L^2 - 2 / L * ∑ i, y i * z i + ∑ i, (z i)^2 := by
    have h1 : ∀ i, (y i / L - z i)^2 = (y i)^2 / L^2 - 2 / L * (y i * z i) + (z i)^2 := by
      intro i; field_simp; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rfl
  rw [hexp, hyW z hzW, mul_zero, sub_zero, hL2] at hsq
  have hz2 : 0 ≤ ∑ i, (z i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have : P / Q ≤ ε^2 := by linarith
  rw [div_le_iff₀ hQpos] at this
  linarith

end P2MModal

theorem solution {n : ℕ} (hn : 0 < n) (rates : Fin n → ℝ)
    (hrates : ∀ i, 0 < rates i) (hsort : Monotone rates)
    (A B t₀ T ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (hε : 0 ≤ ε) :
    let kstar := MUT_RequiredModalDimension rates A B t₀ T ε
    (∀ k : ℕ,
      (∃ W : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ W ≤ k ∧
        MUT_ModalAccuracy rates A B t₀ T ε W) ↔ kstar ≤ k) ∧
    Module.finrank ℝ (MUT_HeadSpace n kstar) = kstar ∧
    MUT_ModalAccuracy rates A B t₀ T ε (MUT_HeadSpace n kstar) := by
  intro kstar
  have hkn : kstar ≤ n := P2MModal.req_le_n rates A B t₀ T ε
  have hacc : MUT_ModalAccuracy rates A B t₀ T ε (MUT_HeadSpace n kstar) :=
    P2MModal.accuracy_head rates hrates hsort A B t₀ T ε hA hB ht₀ hT hε kstar rfl
  have hfr : Module.finrank ℝ (MUT_HeadSpace n kstar) = kstar := P2MModal.head_finrank n kstar hkn
  refine ⟨fun k => ⟨?_, ?_⟩, hfr, hacc⟩
  · rintro ⟨W, hWk, hWacc⟩
    by_contra h
    push_neg at h
    exact P2MModal.lower_bound rates hrates hsort A B t₀ T ε hA hB ht₀ hT hε W
      (lt_of_le_of_lt hWk h) hWacc
  · intro hk
    exact ⟨_, hfr.le.trans hk, hacc⟩
