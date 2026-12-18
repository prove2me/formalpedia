-- Prove2me | solution 1 for EDPMBandit.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T22:31:35.629453+00:00
-- url     : https://prove2.me/submissions/1826200f-2e53-4bc3-84a9-cc00be1678eb

import Mathlib
import Definitions.hex_09.hex_5b.Def_EDPMBandit_Model
import Definitions.hex_5d.hex_09.Def_EDPMBandit_Conditions

open MeasureTheory ProbabilityTheory
noncomputable section
open EDPMBandit
namespace ArmPath
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒱 : Type*} [MeasurableSpace 𝒱]
variable (S : DistSpace) (N : Seminorm ℝ S.L) (M : BanditModel K Ω 𝒱) (π : Policy K 𝒱)
open Finset
lemma inc (i : Fin K) (T : ℕ) (ω : Ω) :
    pulls M π i (T+1) ω = pulls M π i T ω + if arm M π (T+1) ω = i then 1 else 0 := by
  simp [pulls,ImprovedLinBandits.UCBDelta.pullCount,range_add_one, filter_insert]
  split <;> simp_all

lemma count_le (i : Fin K) (T : ℕ) (ω : Ω) : pulls M π i T ω ≤ T := by
  unfold pulls ImprovedLinBandits.UCBDelta.pullCount
  exact (card_filter_le _ _).trans (card_range _).le

def stack (i : Fin K) (t : ℕ) (ω : Ω) := ∑ j ∈ range t, S.step (M.X i j ω)
lemma path (T : ℕ) (ω : Ω) :
    (∑ j ∈ range T, S.step (obsReward M π (j+1) ω)) =
      ∑ i, stack S M i (pulls M π i T ω) ω := by
  induction T with
  | zero => simp [stack,pulls,ImprovedLinBandits.UCBDelta.pullCount]
  | succ T ih =>
    let a := arm M π (T+1) ω
    have eq (i : Fin K) : stack S M i (pulls M π i (T+1) ω) ω =
        stack S M i (pulls M π i T ω) ω + if a=i then S.step (obsReward M π (T+1) ω) else 0 := by
      rw [inc]
      by_cases h : a=i
      · subst i
        simp [a,stack,sum_range_succ,obsReward]
      · simp [show arm M π (T+1) ω ≠ i from h,h]
    simp_rw [eq]
    rw [sum_range_succ,ih,sum_add_distrib]
    simp

lemma unnorm (i : Fin K) (t : ℕ) (ω : Ω) :
    (t:ℝ) • empArm S M i t ω = stack S M i t ω := by
  by_cases ht : t=0
  · subst t; simp [stack]
  rw [empArm,DistSpace.emp,smul_inv_smul₀ (by positivity : (t:ℝ) ≠ 0)]
  exact Fin.sum_univ_eq_sum_range (fun j => S.step (M.X i j ω)) t

lemma decomp (T : ℕ) (ω : Ω) :
    empPolicy S M π T ω - pseudoEmp S M π T ω =
      (T:ℝ)⁻¹ • ∑ i, (pulls M π i T ω:ℝ) • (empArm S M i (pulls M π i T ω) ω - armDist S M i) := by
  simp_rw [smul_sub,unnorm]
  rw [sum_sub_distrib,smul_sub,← path,empPolicy,DistSpace.emp,pseudoEmp,
    Fin.sum_univ_eq_sum_range (fun j => S.step (obsReward M π (j+1) ω))]

def fail (T : ℕ) (x : ℝ) (i : Fin K) (t : ℕ) : Set Ω :=
  {ω | x*T/(K*t:ℝ) ≤ N (empArm S M i t ω - armDist S M i)}

lemma cover (T : ℕ) (hT : 1 ≤ T) (hK : 0 < K) (x : ℝ) (hx : 0 < x) :
    {ω | x < N (empPolicy S M π T ω - pseudoEmp S M π T ω)} ⊆
      ⋃ i : Fin K, ⋃ t ∈ Icc 1 T, fail S N M T x i t := by
  intro ω h
  by_contra h0
  have b (i : Fin K) :
      N ((pulls M π i T ω:ℝ) • (empArm S M i (pulls M π i T ω) ω - armDist S M i)) ≤ x*T/K := by
    let t := pulls M π i T ω
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases ht : t=0
    · rw [show pulls M π i T ω = 0 from ht,Nat.cast_zero,zero_mul]
      positivity
    have e : ω ∉ fail S N M T x i t :=
      fun he => h0 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨t,mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr ht,count_le M π i T ω⟩,he⟩⟩)
    have g : N (empArm S M i t ω - armDist S M i) < x*T/(K*t:ℝ) := lt_of_not_ge e
    refine (mul_le_mul_of_nonneg_left g.le (Nat.cast_nonneg t)).trans_eq ?_
    field_simp
  change x < N (empPolicy S M π T ω - pseudoEmp S M π T ω) at h
  have tri (s : Finset (Fin K)) (f : Fin K → S.L) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)
  apply not_le_of_gt h
  rw [decomp,map_smul_eq_mul,Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((tri _ _).trans (sum_le_sum fun i _ => b i))
    (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
end ArmPath
open ArmPath Finset
open scoped ENNReal

theorem solution {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒱 : Type*} [MeasurableSpace 𝒱]
    (S : DistSpace) (N : Seminorm ℝ S.L) (M : BanditModel K Ω 𝒱) (υ : ℝ)
    (hReq2 : StabilityReq2 S N M υ) (π : Policy K 𝒱) (T : ℕ) (hT : 1 ≤ T) (x : ℝ)
    (hx : 0 ≤ x) :
    M.P {ω | x < N (empPolicy S M π T ω - pseudoEmp S M π T ω)} ≤
      ENNReal.ofReal (2 * K * T * Real.exp (-(υ * T * x ^ 2 / K ^ 2))) := by
  let : IsProbabilityMeasure M.P := M.isProb
  have hK : 0 < K := by
    by_contra! h
    have he : (Set.univ : Set Ω) ≠ ∅ := by intro q;have g := measure_univ (μ:=M.P);rw [q,measure_empty] at g; exact zero_ne_one g
    obtain ⟨ω,_⟩ := Set.nonempty_iff_ne_empty.mpr he
    have a := (arm M π 1 ω).isLt
    omega
  rcases hx.eq_or_lt with h|h
  · subst x
    refine (measure_mono (Set.subset_univ _)).trans ?_
    rw [measure_univ]
    simp only [zero_pow (show 2 ≠ 0 by decide),mul_zero,zero_div,neg_zero,Real.exp_zero,mul_one]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have a : (1:ℝ) ≤ K := by exact_mod_cast hK
    have b : (1:ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  let c := 2 * Real.exp (-(υ * T * x ^ 2 / K ^ 2))
  have f (i : Fin K) (t : ℕ) (ht : t ∈ Icc 1 T) : M.P (fail S N M T x i t) ≤ ENNReal.ofReal c := by
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    refine (hReq2.2 i t ht1 (x*T/(K*t:ℝ)) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold c
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp,neg_le_neg_iff]
    have hv := hReq2.1
    have htt : (t:ℝ) ≤ T := by exact_mod_cast ht2
    calc
      _ = (υ * T * x^2 / (K:ℝ)^2) * 1 := (mul_one _).symm
      _ ≤ (υ * T * x^2 / (K:ℝ)^2) * (T/t) :=
        mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr htt) (by positivity)
      _ = _ := by field_simp
  refine (measure_mono (cover S N M π T hT hK x h)).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin K, ∑ _t ∈ Icc 1 T, ENNReal.ofReal c := by
      apply Finset.sum_le_sum
      intro i _
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (f i))
    _ = _ := by
      simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      unfold c
      ring

end
