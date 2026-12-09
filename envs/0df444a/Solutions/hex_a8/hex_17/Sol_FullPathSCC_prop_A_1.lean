-- Prove2me | solution 1 for FullPathSCC.prop_A_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:28:54.617137+00:00
-- url     : https://prove2.me/submissions/01016a6d-05f8-4cc4-9a17-8fe4733ac305

import Mathlib
import Definitions.hex_37.hex_14.Def_FullPathSCC_continuationUtility

open MeasureTheory FullPathSCC

private lemma condExp_pos_ae {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {g : Ω → ℝ} (hg : Integrable g P) (hg_pos : ∀ ω, 0 < g ω) :
    ∀ᵐ ω ∂P, 0 < (P[g | m]) ω := by
  let Z := P[g | m]
  have hZ_meas : Measurable[m] Z := stronglyMeasurable_condExp.measurable
  let A : Set Ω := {ω | Z ω ≤ 0}
  have hA_m : MeasurableSet[m] A := measurableSet_le hZ_meas measurable_const
  have hA : MeasurableSet[m0] A := hm A hA_m
  have h_eq : ∫ ω in A, Z ω ∂P = ∫ ω in A, g ω ∂P := setIntegral_condExp hm hg hA_m
  have h_le : ∫ ω in A, Z ω ∂P ≤ 0 := setIntegral_nonpos hA (fun ω hω => hω)
  have h_ge : 0 ≤ ∫ ω in A, g ω ∂P := setIntegral_nonneg hA (fun ω _ => (hg_pos ω).le)
  have h_zero : ∫ ω in A, g ω ∂P = 0 := le_antisymm (h_eq ▸ h_le) h_ge
  have h_ae_zero : ∀ᵐ ω ∂(P.restrict A), g ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => (hg_pos ω).le) hg.integrableOn).mp h_zero
  have h_imp : ∀ᵐ ω ∂P, ω ∈ A → g ω = 0 := (ae_restrict_iff' hA).mp h_ae_zero
  filter_upwards [h_imp] with ω hω
  by_contra hle
  push Not at hle
  exact (hg_pos ω).ne' (hω hle)

private lemma sum_Icc_succ_split (β : ℝ) (u : ℕ → ℝ) (t N : ℕ) (ht : t < N) :
    ∑ s ∈ Finset.Icc t N, β ^ (s - t) * u s =
      u t + β * ∑ s ∈ Finset.Icc (t + 1) N, β ^ (s - (t + 1)) * u s := by
  have h_eq : Finset.Icc t N = insert t (Finset.Icc (t + 1) N) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h_not_mem : t ∉ Finset.Icc (t + 1) N := by
    simp
  rw [h_eq, Finset.sum_insert h_not_mem, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_Icc] at hs
  have hsub : s - t = (s - (t + 1)) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (k β : ℝ) (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β < 1) (N : ℕ)
    (u : ℕ → Ω → ℝ) (hu : ∀ s ≤ N, StronglyMeasurable[ℱ s] (u s))
    (hint : ∀ t ≤ N, Integrable
      (fun ω => Real.exp (-(k * β ^ t) * ∑ s ∈ Finset.Icc t N, β ^ (s - t) * u s ω)) P) :
    ∀ t < N, continuationUtility P ℱ k β N u t =ᵐ[P] fun ω =>
      u t ω + fullPathCE P ℱ k β t (fun ω' => β * continuationUtility P ℱ k β N u (t + 1) ω') ω := by
  intro t ht
  have hkt_pos : 0 < k * β ^ t := mul_pos hk (pow_pos hβ0 t)
  have hkt1_pos : 0 < k * β ^ (t + 1) := mul_pos hk (pow_pos hβ0 (t + 1))
  have hkt_ne : k * β ^ t ≠ 0 := hkt_pos.ne'
  have hkt1_ne : k * β ^ (t + 1) ≠ 0 := hkt1_pos.ne'
  let Y : ℕ → Ω → ℝ := fun j ω =>
    Real.exp (-(k * β ^ j) * ∑ s ∈ Finset.Icc j N, β ^ (s - j) * u s ω)
  let f : Ω → ℝ := fun ω => Real.exp (-(k * β ^ t) * u t ω)
  have hY_split : Y t = fun ω => f ω * Y (t + 1) ω := by
    funext ω
    dsimp [Y, f]
    rw [sum_Icc_succ_split β (fun s => u s ω) t N ht, ← Real.exp_add]
    congr 1
    rw [pow_succ]
    ring
  have hf_sm : StronglyMeasurable[ℱ t] f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      (hu t ht.le)
  have hY_int : Integrable (Y t) P := hint t ht.le
  have hY1_int : Integrable (Y (t + 1)) P := hint (t + 1) ht
  have hZ1_pos : ∀ᵐ ω ∂P, 0 < (P[Y (t + 1) | ℱ (t + 1)]) ω :=
    condExp_pos_ae P (ℱ.le (t + 1)) hY1_int (fun ω => Real.exp_pos _)
  have hZ0_pos : ∀ᵐ ω ∂P, 0 < (P[Y (t + 1) | ℱ t]) ω :=
    condExp_pos_ae P (ℱ.le t) hY1_int (fun ω => Real.exp_pos _)
  have h_pull : P[Y t | ℱ t] =ᵐ[P] fun ω => f ω * (P[Y (t + 1) | ℱ t]) ω := by
    have hY_eq : f * Y (t + 1) = Y t := hY_split.symm
    have hmul_int : Integrable (f * Y (t + 1)) P := hY_eq ▸ hY_int
    have hmul : P[f * Y (t + 1) | ℱ t] =ᵐ[P] f * P[Y (t + 1) | ℱ t] :=
      condExp_mul_of_stronglyMeasurable_left hf_sm hmul_int hY1_int
    rw [hY_eq] at hmul
    exact hmul
  have h_inner_ae :
      (fun ω' => Real.exp (-(k * β ^ t) * (β * continuationUtility P ℱ k β N u (t + 1) ω')))
        =ᵐ[P] P[Y (t + 1) | ℱ (t + 1)] := by
    filter_upwards [hZ1_pos] with ω' hpos
    unfold continuationUtility fullPathCE
    have h_alg :
        -(k * β ^ t) * (β * (-(1 / (k * β ^ (t + 1))) *
          Real.log ((P[Y (t + 1) | ℱ (t + 1)]) ω'))) =
        Real.log ((P[Y (t + 1) | ℱ (t + 1)]) ω') := by
      have hpow : k * β ^ (t + 1) = k * β ^ t * β := by rw [pow_succ]; ring
      rw [hpow]
      field_simp [hkt_ne, hβ0.ne']
    change Real.exp (-(k * β ^ t) * (β * (-(1 / (k * β ^ (t + 1))) *
      Real.log ((P[Y (t + 1) | ℱ (t + 1)]) ω')))) = (P[Y (t + 1) | ℱ (t + 1)]) ω'
    rw [h_alg, Real.exp_log hpos]
  have h_tower :
      P[fun ω' => Real.exp (-(k * β ^ t) * (β * continuationUtility P ℱ k β N u (t + 1) ω')) | ℱ t]
        =ᵐ[P] P[Y (t + 1) | ℱ t] := by
    exact (condExp_congr_ae h_inner_ae).trans
      (condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1)))
  filter_upwards [h_pull, h_tower, hZ0_pos] with ω hpull htow hpos
  unfold continuationUtility fullPathCE
  change -(1 / (k * β ^ t)) * Real.log ((P[Y t | ℱ t]) ω) =
    u t ω + -(1 / (k * β ^ t)) *
      Real.log ((P[fun ω' => Real.exp (-(k * β ^ t) *
        (β * continuationUtility P ℱ k β N u (t + 1) ω')) | ℱ t]) ω)
  rw [hpull, htow, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp [hkt_ne]
  ring
