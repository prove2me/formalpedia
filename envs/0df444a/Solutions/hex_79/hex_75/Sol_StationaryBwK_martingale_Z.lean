-- Prove2me | solution 1 for StationaryBwK.martingale_Z
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:48:27.235463+00:00
-- url     : https://prove2.me/submissions/308591b9-4787-4362-8e79-37d5aac46ade

import Mathlib
import Definitions.hex_9b.hex_4b.Def_StationaryBwK_Play
import Definitions.hex_38.hex_1a.Def_StationaryBwK_Model

open MeasureTheory

namespace StationaryBwK

/-- the match term of `zProc` at round `t` -/
noncomputable def hTerm {Ω : Type*} {d K : ℕ} (ρ : ℝ) (I : ℕ → Ω → Option (Fin d))
    (c : ℕ → Fin d → Fin K → Ω → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) (t : ℕ) (a : Fin K)
    (ω : Ω) : ℝ :=
  match I t ω with
  | none => 0
  | some i => (1 / ρ) * (c t i a ω - C t ω i a)

theorem aux_zProc_succ {Ω : Type*} {d K : ℕ} (ρ : ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (C : ℕ → Ω → Fin d → Fin K → ℝ) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (I : ℕ → Ω → Option (Fin d)) (τ : ℕ) (a : Fin K) (ω : Ω) :
    zProc ρ R C r c I (τ+1) a ω = zProc ρ R C r c I τ a ω +
      ((R (τ+1) ω a - r (τ+1) a ω) + hTerm ρ I c C (τ+1) a ω) := by
  unfold zProc hTerm
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  abel

theorem aux_condExp_Icc {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ Set.Icc (0:ℝ) 1 := by
  have a0 : 0 ≤ᵐ[μ] μ[f | m] := condExp_nonneg (Filter.Eventually.of_forall h0)
  have a1 : μ[f | m] ≤ᵐ[μ] μ[fun _ : Ω => (1:ℝ) | m] :=
    condExp_mono hf (integrable_const _) (Filter.Eventually.of_forall h1)
  have hc : μ[fun _ : Ω => (1:ℝ) | m] = fun _ => 1 := condExp_const (μ := μ) hm (1:ℝ)
  filter_upwards [a0, a1] with ω h0 h1
  rw [hc] at h1
  exact ⟨h0, h1⟩


theorem aux_match_eq {d : ℕ} (ρ : ℝ) (c C : Fin d → ℝ) (j : Option (Fin d)) :
    (match j with | none => 0 | some i => (1 / ρ) * (c i - C i)) =
      ∑ i : Fin d, (if j = some i then (1 / ρ) * (c i - C i) else 0) := by
  cases j with
  | none => simp
  | some k => simp [Finset.sum_ite_eq]

theorem aux_I_meas {Ω : Type*} {d K : ℕ} {m : MeasurableSpace Ω}
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d)) (t : ℕ)
    (h : choiceSigma A I t ≤ m) (s : Set (Option (Fin d))) :
    MeasurableSet[m] (I t ⁻¹' s) := by
  apply h
  have h2 : MeasurableSpace.comap (I t) ⊤ ≤ choiceSigma A I t := le_sup_right
  exact h2 _ ⟨s, trivial, rfl⟩


section Ctx
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℋ : Filtration ℕ m0} {d K : ℕ} {T : ℕ} {B : ℝ} {a₀ : Fin K}
  {R : ℕ → Ω → Fin K → ℝ} {C : ℕ → Ω → Fin d → Fin K → ℝ}
  {A : ℕ → Ω → Fin K} {I : ℕ → Ω → Option (Fin d)}

theorem aux_R_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) : Integrable (fun ω => R t ω a) μ := by
  obtain ⟨hR1, hC1, hR0, hC0, hRm, hCm⟩ := hEnv
  have hm : Measurable (fun ω => R t ω a) := (hRm t ht a).mono (ℋ.le t) le_rfl
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have := hR1 t ht ω a
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem aux_C_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (i : Fin d) (a : Fin K) : Integrable (fun ω => C t ω i a) μ := by
  obtain ⟨hR1, hC1, hR0, hC0, hRm, hCm⟩ := hEnv
  have hm : Measurable (fun ω => C t ω i a) := (hCm t ht i a).mono (ℋ.le t) le_rfl
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have := hC1 t ht ω i a
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem aux_rCond_mem (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) : ∀ᵐ ω ∂μ, rCond μ ℋ R t a ω ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := hEnv.1
  exact aux_condExp_Icc (ℋ.le _) (aux_R_int hEnv ht a)
    (fun ω => (h1 t ht ω a).1) (fun ω => (h1 t ht ω a).2)

theorem aux_cCond_mem (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (i : Fin d) (a : Fin K) : ∀ᵐ ω ∂μ, cCond μ ℋ C t i a ω ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := hEnv.2.1
  exact aux_condExp_Icc (ℋ.le _) (aux_C_int hEnv ht i a)
    (fun ω => (h1 t ht ω i a).1) (fun ω => (h1 t ht ω i a).2)

theorem aux_H_condExp_term (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) (i : Fin d) :
    μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1)] =ᵐ[μ] 0 := by
  have hFG : ℋ (t - 1) ≤ (ℋ (t - 1) ⊔ choiceSigma A I t) := le_sup_left
  have hGm : (ℋ (t - 1) ⊔ choiceSigma A I t) ≤ m0 := sup_le (ℋ.le _) ((hPl.1 t ht).trans (ℋ.le t))
  have hS : MeasurableSet[(ℋ (t - 1) ⊔ choiceSigma A I t)] {ω | I t ω = some i} :=
    (le_sup_right : choiceSigma A I t ≤ (ℋ (t - 1) ⊔ choiceSigma A I t)) _ (aux_I_meas A I t le_rfl {some i})
  have hcc_int : Integrable (cCond μ ℋ C t i a) μ := integrable_condExp
  have hC_int := aux_C_int (μ := μ) hEnv ht i a
  have hg_int : Integrable (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) μ :=
    (hcc_int.sub hC_int).const_mul _
  have h1 := condExp_indicator (m := (ℋ (t - 1) ⊔ choiceSigma A I t)) hg_int hS
  have hcc_G : μ[cCond μ ℋ C t i a | ℋ (t - 1) ⊔ choiceSigma A I t] = cCond μ ℋ C t i a :=
    condExp_of_stronglyMeasurable hGm (stronglyMeasurable_condExp.mono hFG) hcc_int
  have hCG : μ[fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] cCond μ ℋ C t i a := hPl.2.2 t ht i a
  have hsub : μ[cCond μ ℋ C t i a - fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t]
      =ᵐ[μ] μ[cCond μ ℋ C t i a | ℋ (t - 1) ⊔ choiceSigma A I t] - μ[fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t] := condExp_sub hcc_int hC_int _
  have hgeq : (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) =
      (1 / ρ) • (cCond μ ℋ C t i a - fun ω => C t ω i a) := by
    funext ω; simp [smul_eq_mul]
  have hsmul := condExp_smul (μ := μ) (1 / ρ) (cCond μ ℋ C t i a - fun ω => C t ω i a) (ℋ (t - 1) ⊔ choiceSigma A I t)
  have h2 : μ[fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a) | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] 0 := by
    rw [hgeq]
    filter_upwards [hsmul, hsub, hCG] with ω e1 e2 e3
    rw [e1]
    simp only [Pi.smul_apply, Pi.sub_apply] at e2 ⊢
    rw [e2, hcc_G, e3]
    simp
  have h3 : μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] 0 := by
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1, Set.indicator_apply]
    split_ifs
    · exact e2
    · rfl
  have h4 := condExp_condExp_of_le (μ := μ) (f := ({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a))) hFG hGm
  have h5 : μ[μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1) ⊔ choiceSigma A I t] | ℋ (t - 1)] =ᵐ[μ] μ[(0 : Ω → ℝ) | ℋ (t - 1)] :=
    condExp_congr_ae h3
  rw [condExp_zero] at h5
  exact h4.symm.trans h5



theorem aux_H_eq (I : ℕ → Ω → Option (Fin d)) (ρ : ℝ) (t : ℕ) (a : Fin K)
    (c : ℕ → Fin d → Fin K → Ω → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) :
    (fun ω => hTerm ρ I c C t a ω) =
      ∑ i : Fin d, ({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (c t i a ω - C t ω i a)) := by
  funext ω
  rw [Finset.sum_apply]
  refine (aux_match_eq ρ (fun i => c t i a ω) (fun i => C t ω i a) (I t ω)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : I t ω = some i <;> simp [h, Set.indicator]

theorem aux_H_condExp (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    μ[fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω | ℋ (t - 1)] =ᵐ[μ] 0 := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a))) μ := by
    intro i _
    exact (((integrable_condExp).sub (aux_C_int hEnv ht i a)).const_mul _).indicator
      ((ℋ.le t) _ (aux_I_meas A I t (hPl.1 t ht) {some i}))
  have h1 := condExp_finsetSum hint (ℋ (t - 1))
  have h2 : ∀ i : Fin d, μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1)] =ᵐ[μ] 0 :=
    fun i => aux_H_condExp_term hEnv hPl ρ ht a i
  filter_upwards [h1, ae_all_iff.2 h2] with ω e1 e2
  rw [e1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => e2 i

theorem aux_H_int (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    Integrable (fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω) μ := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  refine integrable_finsetSum' Finset.univ fun i _ => ?_
  exact (((integrable_condExp).sub (aux_C_int hEnv ht i a)).const_mul _).indicator
      ((ℋ.le t) _ (aux_I_meas A I t (hPl.1 t ht) {some i}))

theorem aux_H_sm (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    StronglyMeasurable[ℋ t] (fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω) := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  refine Finset.stronglyMeasurable_sum Finset.univ fun i _ => ?_
  refine StronglyMeasurable.indicator ?_ (aux_I_meas A I t (hPl.1 t ht) {some i})
  refine StronglyMeasurable.const_mul (StronglyMeasurable.sub ?_ ?_) _
  · exact stronglyMeasurable_condExp.mono (ℋ.mono (Nat.sub_le t 1))
  · exact (hEnv.2.2.2.2.2 t ht i a).stronglyMeasurable


theorem aux_z_sm (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) :
    ∀ τ, τ ≤ T → StronglyMeasurable[ℋ τ]
      (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω) := by
  intro τ
  induction τ with
  | zero =>
    intro _
    have : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω) = fun _ => 0 := by
      funext ω; simp [zProc]
    rw [this]; exact stronglyMeasurable_const
  | succ n ih =>
    intro hn
    have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
    have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
        fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω +
          ((R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
      funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
    rw [e]
    have h1 := (ih (by omega)).mono (ℋ.mono (Nat.le_succ n))
    have h2 : StronglyMeasurable[ℋ (n+1)] (fun ω => R (n+1) ω a) :=
      (hEnv.2.2.2.2.1 (n+1) ht a).stronglyMeasurable
    have h3 : StronglyMeasurable[ℋ (n+1)] (rCond μ ℋ R (n+1) a) :=
      stronglyMeasurable_condExp.mono (ℋ.mono (Nat.sub_le (n+1) 1))
    exact h1.add ((h2.sub h3).add (aux_H_sm hEnv hPl ρ ht a))

theorem aux_z_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPl : IsBwKPlayer μ ℋ T R C A I)
    (ρ : ℝ) (a : Fin K) :
    ∀ τ, τ ≤ T → Integrable (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω) μ := by
  intro τ
  induction τ with
  | zero =>
    intro _
    have : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω) = fun _ => 0 := by
      funext ω; simp [zProc]
    rw [this]; exact integrable_zero _ _ _
  | succ n ih =>
    intro hn
    have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
    have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
        fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω +
          ((R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
      funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
    rw [e]
    exact (ih (by omega)).add (((aux_R_int hEnv ht a).sub integrable_condExp).add
      (aux_H_int hEnv hPl ρ ht a))

theorem aux_inc_condExp (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) {n : ℕ} (ht : n + 1 ∈ Finset.Icc 1 T) :
    μ[fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω
      | ℋ n] =ᵐ[μ] 0 := by
  have i1 : Integrable (fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω) μ :=
    (aux_R_int hEnv ht a).sub integrable_condExp
  have i2 := aux_H_int hEnv hPl ρ ht a
  have s1 : μ[fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω
      | ℋ n] =ᵐ[μ] μ[fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω | ℋ n] +
        μ[fun ω => hTerm ρ I (cCond μ ℋ C) C (n+1) a ω | ℋ n] := condExp_add i1 i2 (ℋ n)
  have s2 : μ[fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω | ℋ n] =ᵐ[μ]
      μ[fun ω => R (n+1) ω a | ℋ n] - μ[rCond μ ℋ R (n+1) a | ℋ n] :=
    condExp_sub (aux_R_int hEnv ht a) integrable_condExp (ℋ n)
  have s3 : μ[rCond μ ℋ R (n+1) a | ℋ n] = rCond μ ℋ R (n+1) a :=
    condExp_of_stronglyMeasurable (ℋ.le n) stronglyMeasurable_condExp integrable_condExp
  have s5 : μ[fun ω => hTerm ρ I (cCond μ ℋ C) C (n+1) a ω | ℋ n] =ᵐ[μ] 0 :=
    aux_H_condExp hEnv hPl ρ ht a
  filter_upwards [s1, s2, s5] with ω e1 e2 e5
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 e5 ⊢
  rw [e1, e2, e5]
  have s4 : μ[fun ω => R (n+1) ω a | ℋ n] = rCond μ ℋ R (n+1) a := rfl
  rw [s4, s3]
  simp


theorem aux_martingale_Z (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) :
    Martingale (fun τ ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ := by
  refine martingale_nat ?_ ?_ ?_
  · intro n
    exact (aux_z_sm hEnv hPl ρ a (min n T) (min_le_right _ _)).mono (ℋ.mono (min_le_left _ _))
  · intro n
    exact aux_z_int hEnv hPl ρ a (min n T) (min_le_right _ _)
  · intro n
    by_cases hn : n < T
    · have hmin1 : min (n+1) T = n+1 := by omega
      have hmin0 : min n T = n := by omega
      have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
      show (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min n T) a ω) =ᵐ[μ]
        μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min (n+1) T) a ω | ℋ n]
      rw [hmin1, hmin0]
      have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
          (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω) +
          (fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) +
            hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
        funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
      rw [e]
      have hz_int := aux_z_int hEnv hPl ρ a n (by omega)
      have hinc_int : Integrable (fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) +
            hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) μ :=
        ((aux_R_int hEnv ht a).sub integrable_condExp).add (aux_H_int hEnv hPl ρ ht a)
      have c1 := condExp_add hz_int hinc_int (ℋ n)
      have c2 : μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω | ℋ n] =
          fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω :=
        condExp_of_stronglyMeasurable (ℋ.le n) (aux_z_sm hEnv hPl ρ a n (by omega)) hz_int
      have c3 := aux_inc_condExp hEnv hPl ρ a ht
      filter_upwards [c1, c3] with ω e1 e3
      rw [e1]
      simp only [Pi.add_apply, Pi.zero_apply] at e3 ⊢
      rw [c2, e3]
      simp
    · have hmin1 : min (n+1) T = T := by omega
      have hmin0 : min n T = T := by omega
      show (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min n T) a ω) =ᵐ[μ]
        μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min (n+1) T) a ω | ℋ n]
      rw [hmin1, hmin0]
      rw [condExp_of_stronglyMeasurable (ℋ.le n)
        ((aux_z_sm hEnv hPl ρ a T le_rfl).mono (ℋ.mono (by omega)))
        (aux_z_int hEnv hPl ρ a T le_rfl)]

theorem aux_inc_bound (hEnv : IsBwKEnvironment ℋ T a₀ R C) (ρ : ℝ) (hρ : 0 < ρ)
    (a : Fin K) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∀ᵐ ω ∂μ, |(R t ω a - rCond μ ℋ R t a ω) + hTerm ρ I (cCond μ ℋ C) C t a ω| ≤ 1 + 1 / ρ := by
  filter_upwards [aux_rCond_mem hEnv ht a, ae_all_iff.2 fun i => aux_cCond_mem hEnv ht i a]
    with ω hr hc
  have hR := hEnv.1 t ht ω a
  have h1 : |R t ω a - rCond μ ℋ R t a ω| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hR.1, hR.2, hr.1, hr.2]
  have h2 : |hTerm ρ I (cCond μ ℋ C) C t a ω| ≤ 1 / ρ := by
    unfold hTerm
    split
    · simp only [abs_zero]; positivity
    · rename_i i _
      have hC := hEnv.2.1 t ht ω i a
      have hci := hc i
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ρ)]
      have : |cCond μ ℋ C t i a ω - C t ω i a| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hC.1, hC.2, hci.1, hci.2]
      calc 1 / ρ * |cCond μ ℋ C t i a ω - C t ω i a| ≤ 1 / ρ * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / ρ := mul_one _
  calc _ ≤ |R t ω a - rCond μ ℋ R t a ω| + |hTerm ρ I (cCond μ ℋ C) C t a ω| := abs_add_le _ _
    _ ≤ 1 + 1 / ρ := add_le_add h1 h2

theorem aux_martingale_Z_full (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (hT : 1 ≤ T) (hB : 0 < B) (a : Fin K) :
    Martingale
        (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ ∧
      ∀ τ ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        |zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (τ - 1) a ω| ≤ 1 + 1 / rho T B := by
  have hρ : 0 < rho T B := div_pos hB (by exact_mod_cast hT)
  refine ⟨aux_martingale_Z hEnv hPl _ a, ?_⟩
  intro τ hτ
  obtain ⟨n, rfl⟩ : ∃ n, τ = n + 1 := ⟨τ - 1, by simp only [Finset.mem_Icc] at hτ; omega⟩
  have := aux_inc_bound (μ := μ) (I := I) hEnv _ hρ a hτ
  filter_upwards [this] with ω h
  have e := aux_zProc_succ (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω
  simp only [Nat.add_sub_cancel]
  rw [e]
  simpa using h

end Ctx

end StationaryBwK

open StationaryBwK

theorem solution {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I) (a : Fin K) :
    Martingale
        (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ ∧
      ∀ τ ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        |zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (τ - 1) a ω| ≤ 1 + 1 / rho T B :=
  aux_martingale_Z_full hEnv hPlayer hT hB a
