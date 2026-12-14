-- Prove2me | solution 1 for Kyprianou.Ch03.supInfDuality_orderedVectorLaw
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:41:31.574835+00:00
-- url     : https://prove2.me/submissions/a4a31dfd-16c8-49aa-ae95-bb18e303e9b0

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

lemma w14_Kyprianou_Ch03_supInfDuality_orderedVectorLaw_tele (m : ℕ) (g : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin m, if j.val < i.val then (g j.succ - g j.castSucc) else 0) = g i - g 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have : ∀ j : Fin m, (if j.val < (i.succ).val then (g j.succ - g j.castSucc) else 0)
        = (if j.val < (i.castSucc).val then (g j.succ - g j.castSucc) else 0)
          + (if j = i then (g j.succ - g j.castSucc) else 0) := by
      intro j
      by_cases h1 : j.val < i.val
      · have : j ≠ i := fun h => by simp [h] at h1
        simp [h1, this, Nat.lt_succ_of_lt h1]
      · by_cases h2 : j = i
        · subst h2; simp
        · have : ¬ j.val < i.val + 1 := by
            intro h; exact h2 (Fin.ext (by omega))
          simp [h1, h2, this]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ih]
    simp

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (t : NNReal) (m : ℕ) (q : Fin (m + 1) → NNReal)
    (hq : Monotone q) (h0 : q 0 = 0) (hqt : ∀ i, q i ≤ t) :
    P.map (fun ω : Omega => fun i => X (t - q i) ω - X t ω) =
    P.map (fun ω : Omega => fun i => -X (q i) ω) := by
  have hXm : ∀ s, AEMeasurable (X s) P := by
    intro s
    have h := (hX.stationary_increments 0 s).aemeasurable_snd
    have e : increment X 0 s = X s := by
      funext ω; simp [increment, hX.start_zero]
    rwa [e] at h
  let A : Fin m → Omega → ℝ := fun j ω => X (t - q j.castSucc) ω - X (t - q j.succ) ω
  let B : Fin m → Omega → ℝ := fun j ω => X (q j.succ) ω - X (q j.castSucc) ω
  let L : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun v i => ∑ j : Fin m, if j.val < i.val then v j else 0
  have hL : Measurable L := by
    refine measurable_pi_lambda _ (fun i => ?_)
    refine Finset.measurable_sum _ (fun j _ => ?_)
    by_cases h : j.val < i.val
    · simp only [h, if_true]; exact measurable_pi_apply j
    · simp only [h, if_false]; exact measurable_const
  have hAm : ∀ j, AEMeasurable (A j) P := fun j => (hXm _).sub (hXm _)
  have hBm : ∀ j, AEMeasurable (B j) P := fun j => (hXm _).sub (hXm _)
  have hBind : iIndepFun B P := hX.indep_increments m q hq
  have hAind : iIndepFun A P := by
    have h := hX.indep_increments m (fun k => t - q (Fin.rev k))
      (fun a b hab => tsub_le_tsub_left (hq (Fin.rev_le_rev.2 hab)) t)
    have h' : iIndepFun (fun k : Fin m => A (Fin.rev k)) P := by
      convert h using 1
      funext k ω
      simp [A, increment, Fin.rev_castSucc, Fin.rev_succ]
    have h'' := h'.precomp (g := Fin.rev) Fin.rev_injective
    simpa [Function.comp_def] using h''
  have hlaw : ∀ j, P.map (A j) = P.map (B j) := by
    intro j
    have hle : q j.castSucc ≤ q j.succ := hq (Fin.castSucc_le_succ j)
    have h1 := (hX.stationary_increments (t - q j.succ) (q j.succ - q j.castSucc)).map_eq
    have h2 := (hX.stationary_increments (q j.castSucc) (q j.succ - q j.castSucc)).map_eq
    have e1 : t - q j.succ + (q j.succ - q j.castSucc) = t - q j.castSucc := by
      have := hqt j.succ
      rw [← NNReal.coe_inj]
      push_cast [NNReal.coe_sub this, NNReal.coe_sub hle, NNReal.coe_sub (hle.trans this)]
      ring
    have e2 : q j.castSucc + (q j.succ - q j.castSucc) = q j.succ := add_tsub_cancel_of_le hle
    rw [e1] at h1
    rw [e2] at h2
    have eA : A j = increment X (t - q j.succ) (t - q j.castSucc) := rfl
    have eB : B j = increment X (q j.castSucc) (q j.succ) := rfl
    rw [eA, eB, h1, h2]
  have hjoint : P.map (fun ω j => A j ω) = P.map (fun ω j => B j ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hAm).1 hAind,
      (iIndepFun_iff_map_fun_eq_pi_map hBm).1 hBind]
    congr 1
    funext j
    exact hlaw j
  have e1 : (fun ω : Omega => fun i => X (t - q i) ω - X t ω)
      = (fun v i => - v i) ∘ L ∘ (fun ω j => A j ω) := by
    funext ω i
    have := w14_Kyprianou_Ch03_supInfDuality_orderedVectorLaw_tele m (fun i => X (t - q i) ω) i
    simp only [Function.comp, L, A]
    have h2 : (∑ j : Fin m, if j.val < i.val then
        (X (t - q j.castSucc) ω - X (t - q j.succ) ω) else 0)
        = - ∑ j : Fin m, if j.val < i.val then
        (X (t - q j.succ) ω - X (t - q j.castSucc) ω) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> ring
    rw [h2, this, h0]
    simp
  have e2 : (fun ω : Omega => fun i => -X (q i) ω)
      = (fun v i => - v i) ∘ L ∘ (fun ω j => B j ω) := by
    funext ω i
    have := w14_Kyprianou_Ch03_supInfDuality_orderedVectorLaw_tele m (fun i => X (q i) ω) i
    simp only [Function.comp, L, B]
    rw [this, h0, hX.start_zero]
    simp
  have hN : Measurable (fun (v : Fin (m + 1) → ℝ) i => - v i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i).neg)
  have k1 := AEMeasurable.map_map_of_aemeasurable (μ := P) (hN.comp hL).aemeasurable
    (aemeasurable_pi_lambda _ hAm)
  have k2 := AEMeasurable.map_map_of_aemeasurable (μ := P) (hN.comp hL).aemeasurable
    (aemeasurable_pi_lambda _ hBm)
  rw [e1, e2]
  rw [hjoint] at k1
  exact k1.symm.trans k2
