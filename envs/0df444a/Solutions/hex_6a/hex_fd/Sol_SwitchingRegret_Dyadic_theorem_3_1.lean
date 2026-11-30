-- Prove2me | solution 1 for SwitchingRegret.Dyadic.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:21.496631+00:00
-- url     : https://prove2.me/submissions/b06ffc6a-c54d-48dd-82b2-9f293c5e6c49

import Theorems.hex_a1.hex_c9.Thm_SwitchingRegret_Dyadic_equation_12
import Theorems.hex_27.hex_8d.Thm_SwitchingRegret_Dyadic_lemma_4_1
import Theorems.hex_f1.hex_eb.Thm_SwitchingRegret_Dyadic_lemma_4_2
import Theorems.hex_54.hex_be.Thm_SwitchingRegret_Dyadic_lemma_4_8
import Theorems.hex_80.hex_be.Thm_SwitchingRegret_Dyadic_run_measurable
import Theorems.hex_39.hex_37.Thm_SwitchingRegret_Dyadic_run_epoch_agree
import Theorems.hex_a7.hex_e6.Thm_SwitchingRegret_Dyadic_run_epoch_structure
import Theorems.hex_f9.hex_78.Thm_SwitchingRegret_Dyadic_epoch_transfer
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.MainGlue
open SwitchingRegret.Dyadic

theorem int_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (g : α → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x, g x ≤ a) : ∫ x, g x ∂μ ≤ a := by
  by_cases hg : Integrable g μ
  · calc ∫ x, g x ∂μ ≤ ∫ _x, a ∂μ := integral_mono hg (integrable_const a) h
      _ = a := by simp
  · rw [integral_undef hg]; exact ha

theorem epochStart_ge_one {K T : ℕ} (R : Trajectory K T) (j : ℕ) (h : epochStart R j ≤ T) :
    1 ≤ epochStart R j := by
  unfold epochStart at *
  split_ifs at * with hne
  · have hm := Finset.min'_mem _ hne
    unfold epochRounds at hm
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  · omega

theorem rounds_empty_of_gt {K T : ℕ} (R : Trajectory K T) (j : ℕ) (h : ¬ epochStart R j ≤ T) :
    epochRounds R j = ∅ := by
  by_contra hne
  have hne' : (epochRounds R j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  apply h
  unfold epochStart
  rw [dif_pos hne']
  have hm := Finset.min'_mem _ hne'
  unfold epochRounds at hm
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2


theorem reg_eq {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
    regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true =
      if epochStart (run ell omega) j ≤ T then
        stoppedRegret ell u j (epochStart (run ell omega) j) (omega (timeKey T j)) else 0 := by
  obtain ⟨-, hag⟩ := run_epoch_agree hK hT ell hell omega j hj
  split_ifs with h
  · obtain ⟨hI, hR⟩ := hag h
    unfold stoppedRegret regretOn
    rw [← hI]
    exact Finset.sum_congr rfl (fun t ht => by rw [hR t ht])
  · rw [rounds_empty_of_gt _ _ h]
    simp [regretOn]

theorem len_eq {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
    ((epochRounds (run ell omega) j).card : ℝ) =
      if epochStart (run ell omega) j ≤ T then
        stoppedLength ell j (epochStart (run ell omega) j) (omega (timeKey T j)) else 0 := by
  obtain ⟨-, hag⟩ := run_epoch_agree hK hT ell hell omega j hj
  split_ifs with h
  · obtain ⟨hI, -⟩ := hag h
    unfold stoppedLength
    rw [hI]
  · rw [rounds_empty_of_gt _ _ h]
    simp

theorem rho_le {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) :
    rho ell j tau xi ≤ T := by
  unfold rho
  simp only
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  · exact le_rfl

theorem stopped_bounds {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T) :
    |stoppedRegret ell u j tau xi| ≤ T ∧ |stoppedLength ell j tau xi| ≤ T := by
  have hrho := rho_le ell j tau xi
  have hcard : ((Finset.Icc tau (rho ell j tau xi)).card : ℝ) ≤ T := by
    have : (Finset.Icc tau (rho ell j tau xi)).card ≤ T := by
      calc (Finset.Icc tau (rho ell j tau xi)).card ≤ (Finset.Icc 1 T).card :=
            Finset.card_le_card (fun t ht => by
              rw [Finset.mem_Icc] at ht ⊢; rw [Finset.mem_Icc] at htau; omega)
        _ = T := by simp
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · unfold stoppedRegret regretOn
    calc |∑ t ∈ Finset.Icc tau (rho ell j tau xi),
          (dot (if true = true then (cont ell j tau xi t).state.q else (cont ell j tau xi t).p) (ell t)
            - ell t (u t))|
        ≤ ∑ t ∈ Finset.Icc tau (rho ell j tau xi),
          |dot (if true = true then (cont ell j tau xi t).state.q else (cont ell j tau xi t).p) (ell t)
            - ell t (u t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc tau (rho ell j tau xi), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' : t ∈ Finset.Icc tau T := by
            rw [Finset.mem_Icc] at ht ⊢; omega
          have ht1 : t ∈ Finset.Icc 1 T := by
            rw [Finset.mem_Icc] at ht' htau ⊢; omega
          obtain ⟨-, -, hq, -⟩ := cont_invariants hK hT ell hell j tau hj htau xi t ht'
          simp only [if_true]
          have hl : ∀ i, ell t i ∈ Set.Icc (0:ℝ) 1 := hell t ht1
          have hd0 : 0 ≤ dot (cont ell j tau xi t).state.q (ell t) := by
            unfold dot
            exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (hl i).1)
          have hd1 : dot (cont ell j tau xi t).state.q (ell t) ≤ 1 := by
            unfold dot
            calc ∑ i, (cont ell j tau xi t).state.q i * ell t i ≤ ∑ i, (cont ell j tau xi t).state.q i :=
                  Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hq.1 i) (hl i).2)
              _ = 1 := hq.2
          have := hl (u t)
          rw [abs_le]; constructor <;> linarith [this.1, this.2]
      _ = ((Finset.Icc tau (rho ell j tau xi)).card : ℝ) := by simp
      _ ≤ T := hcard
  · unfold stoppedLength
    rw [abs_of_nonneg (by positivity)]
    exact hcard

instance uniform01_prob : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01]

instance epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

instance runLaw_prob (T : ℕ) : IsProbabilityMeasure (runLaw T) := by
  unfold runLaw; infer_instance

theorem small_epoch {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) (Bv : ℝ) (hBv : 0 ≤ Bv)
    (hB : ∀ tau ∈ Finset.Icc 1 T, ∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T ≤ Bv) :
    Integrable (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) (runLaw T) ∧
      ∫ omega, regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true ∂runLaw T ≤ Bv := by
  have htr := epoch_transfer hK hT ell hell j hj (fun tau xi => stoppedRegret ell u j tau xi)
    (fun tau _ => (cont_measurable ell u j tau).2.2.1)
    ⟨T, fun tau htau xi => (stopped_bounds hK hT ell hell u j tau hj htau xi).1⟩
  obtain ⟨hint, heq⟩ := htr
  have hfun : (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) =
      (fun omega => if epochStart (run ell omega) j ≤ T then
        stoppedRegret ell u j (epochStart (run ell omega) j) (omega (timeKey T j)) else 0) := by
    funext omega; exact reg_eq hK hT ell hell u omega j hj
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [heq]
  apply int_le_const _ _ hBv
  intro omega
  split_ifs with h
  · exact hB _ (Finset.mem_Icc.mpr ⟨epochStart_ge_one _ _ h, h⟩)
  · exact hBv

theorem large_epoch {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) (a c : ℝ) (ha : 0 ≤ a)
    (hB : ∀ tau ∈ Finset.Icc 1 T, Integrable (stoppedRegret ell u j tau) (epochLaw T) ∧
      Integrable (stoppedLength ell j tau) (epochLaw T) ∧
      (∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T) ≤
        a + c * ∫ xi, stoppedLength ell j tau xi ∂epochLaw T) :
    Integrable (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          c * ((epochRounds (run ell omega) j).card : ℝ)) (runLaw T) ∧
      ∫ omega, (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          c * ((epochRounds (run ell omega) j).card : ℝ)) ∂runLaw T ≤ a := by
  have htr := epoch_transfer hK hT ell hell j hj
    (fun tau xi => stoppedRegret ell u j tau xi - c * stoppedLength ell j tau xi)
    (fun tau _ => ((cont_measurable ell u j tau).2.2.1).sub
      (((cont_measurable ell u j tau).2.2.2.1).const_mul c))
    ⟨T + |c| * T, fun tau htau xi => by
      obtain ⟨h1, h2⟩ := stopped_bounds hK hT ell hell u j tau hj htau xi
      calc |stoppedRegret ell u j tau xi - c * stoppedLength ell j tau xi|
          ≤ |stoppedRegret ell u j tau xi| + |c * stoppedLength ell j tau xi| := abs_sub _ _
        _ ≤ T + |c| * T := by
          rw [abs_mul]
          gcongr⟩
  obtain ⟨hint, heq⟩ := htr
  have hfun : (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          c * ((epochRounds (run ell omega) j).card : ℝ)) =
      (fun omega => if epochStart (run ell omega) j ≤ T then
        stoppedRegret ell u j (epochStart (run ell omega) j) (omega (timeKey T j)) -
          c * stoppedLength ell j (epochStart (run ell omega) j) (omega (timeKey T j)) else 0) := by
    funext omega
    rw [reg_eq hK hT ell hell u omega j hj, len_eq hK hT ell hell omega j hj]
    split_ifs <;> simp
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [heq]
  apply int_le_const _ _ ha
  intro omega
  split_ifs with h
  · have htau := Finset.mem_Icc.mpr ⟨epochStart_ge_one _ _ h, h⟩
    obtain ⟨i1, i2, hle⟩ := hB _ htau
    rw [integral_sub i1 (i2.const_mul c), integral_const_mul]
    linarith
  · exact ha

theorem pointwise_split {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K) (omega : RunSeed T)
    (P : ℕ → Prop) [DecidablePred P] :
    decomposition (run ell omega) ell u ≤
      (∑ j ∈ (Finset.Icc 1 T).filter P,
          regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) +
        (∑ j ∈ (Finset.Icc 1 T).filter (fun j => ¬ P j),
          (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
            eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ))) +
        stabilityMinusCredit (run ell omega) ell := by
  set R := run ell omega with hR
  obtain ⟨_, hNT, _, _, hempty, _⟩ := run_epoch_structure hK hT ell hell omega
  have hsub : Finset.Icc 1 (numEpochs R) ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hNT
  have e1 : (∑ j ∈ Finset.Icc 1 (numEpochs R), regretOn R ell u (epochRounds R j) true) =
      ∑ j ∈ Finset.Icc 1 T, regretOn R ell u (epochRounds R j) true := by
    apply Finset.sum_subset hsub
    intro j _ hj
    rw [hempty j hj]; simp [regretOn]
  have e2 : (∑ j ∈ Finset.Icc 1 (numEpochs R), eta K T j * K * ((epochRounds R j).card : ℝ)) =
      ∑ j ∈ Finset.Icc 1 T, eta K T j * K * ((epochRounds R j).card : ℝ) := by
    apply Finset.sum_subset hsub
    intro j _ hj
    rw [hempty j hj]; simp
  have hpos : ∀ j, 0 ≤ eta K T j * K * ((epochRounds R j).card : ℝ) := by
    intro j
    have : 0 < eta K T j := (constants_facts hK hT).2.2.2.2.2.1 j
    positivity
  have s1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) P
    (fun j => regretOn R ell u (epochRounds R j) true)
  have s2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) P
    (fun j => eta K T j * K * ((epochRounds R j).card : ℝ))
  have s3 : 0 ≤ ∑ j ∈ (Finset.Icc 1 T).filter P, eta K T j * K * ((epochRounds R j).card : ℝ) :=
    Finset.sum_nonneg (fun j _ => hpos j)
  unfold decomposition stabilityMinusCredit
  rw [e1, e2, Finset.sum_sub_distrib]
  linarith

theorem eta_eq (K T j : ℕ) : eta K T j = (2 : ℝ) ^ (j - 1) * eta K T 1 := by
  unfold eta; simp; ring

theorem small_eta {K T S j : ℕ} (h : 4 ^ (j - 1) ≤ S + 1) :
    eta K T j ≤ Real.sqrt ((S + 1 : ℕ) : ℝ) * eta K T 1 := by
  rw [eta_eq K T j]
  have h1 : 0 ≤ eta K T 1 := by unfold eta; positivity
  apply mul_le_mul_of_nonneg_right _ h1
  apply Real.le_sqrt_of_sq_le
  have : ((4 ^ (j - 1) : ℕ) : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by exact_mod_cast h
  calc ((2 : ℝ) ^ (j - 1)) ^ 2 = ((4 ^ (j - 1) : ℕ) : ℝ) := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := this

theorem card_small {K T S : ℕ} (hK : 2 ≤ K) (hT : K < T) (hS : S < T) :
    (((Finset.Icc 1 T).filter (fun j => 4 ^ (j - 1) ≤ S + 1)).card : ℝ) ≤ (L T : ℝ) := by
  have hsub : (Finset.Icc 1 T).filter (fun j => 4 ^ (j - 1) ≤ S + 1) ⊆
      Finset.Icc 1 (Nat.log 2 T + 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc]
    refine ⟨hj.1.1, ?_⟩
    have h2 : 2 ^ (j - 1) ≤ T := by
      calc 2 ^ (j - 1) ≤ 4 ^ (j - 1) := Nat.pow_le_pow_left (by norm_num) _
        _ ≤ S + 1 := hj.2
        _ ≤ T := hS
    have := Nat.le_log_of_pow_le (by norm_num) h2
    omega
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  obtain ⟨hl1, hl8, -, -, hl2, -⟩ := constants_facts hK hT
  have : ((Nat.log 2 T : ℕ) : ℝ) + 1 ≤ (L T : ℝ) := by nlinarith
  calc (((Finset.Icc 1 T).filter (fun j => 4 ^ (j - 1) ≤ S + 1)).card : ℝ)
      ≤ ((Nat.log 2 T + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ L T := by push_cast; linarith

theorem large_sum {K T S : ℕ} (hK : 2 ≤ K) (hT : K < T) :
    ∑ j ∈ (Finset.Icc 1 T).filter (fun j => ¬ 4 ^ (j - 1) ≤ S + 1), 1 / eta K T j ≤
      2 / (Real.sqrt ((S + 1 : ℕ) : ℝ) * eta K T 1) := by
  set k := Nat.log 4 (S + 1) with hk
  have hlt : S + 1 < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : 4 ^ k ≤ S + 1 := Nat.pow_log_le_self 4 (by omega)
  have he1 : 0 < eta K T 1 := (constants_facts hK hT).2.2.2.2.2.1 1
  have hsq : 0 < Real.sqrt ((S + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  -- rewrite terms
  have hterm : ∀ j, 1 / eta K T j = (1 / 2 : ℝ) ^ (j - 1) / eta K T 1 := by
    intro j; rw [eta_eq K T j]; field_simp; rw [← mul_pow]; norm_num
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hsub : (Finset.Icc 1 T).filter (fun j => ¬ 4 ^ (j - 1) ≤ S + 1) ⊆
      Finset.Ico (k + 2) (T + 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    apply hj.2
    calc 4 ^ (j - 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ S + 1 := hle
  have h1 : ∑ j ∈ (Finset.Icc 1 T).filter (fun j => ¬ 4 ^ (j - 1) ≤ S + 1), (1 / 2 : ℝ) ^ (j - 1) ≤
      ∑ j ∈ Finset.Ico (k + 2) (T + 1), (1 / 2 : ℝ) ^ (j - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ j ∈ Finset.Ico (k + 2) (T + 1), (1 / 2 : ℝ) ^ (j - 1) ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have : ∀ i, (1 / 2 : ℝ) ^ (k + 2 + i - 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ i := by
      intro i; rw [← pow_add]; congr 1; omega
    simp_rw [this, ← Finset.mul_sum]
    have := sum_geometric_two_le (T + 1 - (k + 2))
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) (k + 1)]
  have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / Real.sqrt ((S + 1 : ℕ) : ℝ) := by
    rw [one_div_pow, one_div_le_one_div (by positivity) hsq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : ((S + 1 : ℕ) : ℝ) < ((4 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    calc ((S + 1 : ℕ) : ℝ) ≤ ((4 ^ (k + 1) : ℕ) : ℝ) := this.le
      _ = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_le_div_iff₀ he1 (by positivity)]
  calc (∑ j ∈ (Finset.Icc 1 T).filter (fun j => ¬ 4 ^ (j - 1) ≤ S + 1), (1 / 2 : ℝ) ^ (j - 1)) *
        (Real.sqrt ((S + 1 : ℕ) : ℝ) * eta K T 1)
      ≤ (2 * (1 / Real.sqrt ((S + 1 : ℕ) : ℝ))) * (Real.sqrt ((S + 1 : ℕ) : ℝ) * eta K T 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * eta K T 1 := by field_simp

end SwitchingRegret.Dyadic.MainGlue

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.MainGlue

set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) [NeZero K], 2 ≤ K → K < T →
      ∀ (ell : LossTable K), validLoss T ell →
      ∀ (S : ℕ), S < T → ∀ (u : ℕ → Fin K), switches T u ≤ S →
      let f := fun omega : RunSeed T => regretOn (run ell omega) ell u (Finset.Icc 1 T) false
      Measurable f ∧ Integrable f (runLaw T) ∧
        (∫ omega, f omega ∂runLaw T) ≤
          C * Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) * (Real.log T) ^ 4 := by
  obtain ⟨C2, hC2, h42⟩ := lemma_4_2
  refine ⟨13122 * C2 + 19, by positivity, ?_⟩
  intro K T _ hK hT ell hell S hS u hu f
  have h12 : Integrable (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (Finset.Icc 1 T) false) (runLaw T) ∧
      Integrable (fun omega : RunSeed T => decomposition (run ell omega) ell u) (runLaw T) ∧
      (∫ omega, regretOn (run ell omega) ell u (Finset.Icc 1 T) false ∂runLaw T) =
        ∫ omega, decomposition (run ell omega) ell u ∂runLaw T :=
    equation_12 hK hT ell hell S hS u hu
  have hmeas := (run_measurable (T := T) ell u).1
  refine ⟨hmeas, h12.1, ?_⟩
  show (∫ omega, regretOn (run ell omega) ell u (Finset.Icc 1 T) false ∂runLaw T) ≤ _
  obtain ⟨hlT, hL8, hL9, -, -, hetapos, -, -, hKTeta, -⟩ := constants_facts hK hT
  set lT := Real.log T with hlT_def
  set LL := (L T : ℝ) with hLL
  set Q := Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) with hQ
  set s := Real.sqrt (((S + 1 : ℕ) : ℝ)) with hs
  set r := Real.sqrt ((K : ℝ) * T) with hr
  have hQsr : Q = s * r := by
    rw [hQ, hs, hr, mul_assoc, Real.sqrt_mul (by positivity)]
  have hs1 : 1 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; push_cast; linarith [(Nat.cast_nonneg S : (0:ℝ) ≤ S)]
  have hr0 : 0 < r := by rw [hr]; apply Real.sqrt_pos.mpr; have : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
                         have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
                         positivity
  have he1 := hetapos 1
  have hLpos : 0 < LL := by linarith
  -- the split
  set P : ℕ → Prop := fun j => 4 ^ (j - 1) ≤ S + 1 with hP
  set A := (Finset.Icc 1 T).filter P with hA
  set B := (Finset.Icc 1 T).filter (fun j => ¬ P j) with hB
  set Bj : ℕ → ℝ := fun j => C2 * (eta K T j * K * T * LL ^ 2 + Q * LL ^ 3) with hBj
  set aj : ℕ → ℝ := fun j => 3 * (S + 1 : ℕ) * lT / eta K T j with haj
  have hAint : ∀ j ∈ A, Integrable (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) (runLaw T) ∧
      ∫ omega, regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true ∂runLaw T ≤ Bj j := by
    intro j hjA
    have hj : j ∈ Finset.Icc 1 T := (Finset.mem_filter.mp hjA).1
    apply small_epoch hK hT ell hell u j hj (Bj j)
    · have := hetapos j; rw [hBj]; dsimp only
      have : 0 ≤ Q := Real.sqrt_nonneg _
      positivity
    · intro tau htau
      exact (h42 K T hK hT ell hell S hS u hu j tau hj htau).2.2.2
  have hBint : ∀ j ∈ B, Integrable (fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)) (runLaw T) ∧
      ∫ omega, (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)) ∂runLaw T ≤ aj j := by
    intro j hjB
    have hj : j ∈ Finset.Icc 1 T := (Finset.mem_filter.mp hjB).1
    apply large_epoch hK hT ell hell u j hj (aj j) (eta K T j * K)
    · have := hetapos j; rw [haj]; dsimp only; positivity
    · intro tau htau
      exact lemma_4_1 hK hT ell hell S hS u hu j tau hj htau
  obtain ⟨h48i, h48⟩ := lemma_4_8 hK hT ell hell
  have hsumA : Integrable (fun omega : RunSeed T => ∑ j ∈ A,
      regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) (runLaw T) :=
    integrable_finsetSum _ (fun j hj => (hAint j hj).1)
  have hsumB : Integrable (fun omega : RunSeed T => ∑ j ∈ B,
      (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ))) (runLaw T) :=
    integrable_finsetSum _ (fun j hj => (hBint j hj).1)
  have hAB : Integrable (fun omega : RunSeed T => (∑ j ∈ A,
      regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) + ∑ j ∈ B,
      (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
          eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ))) (runLaw T) :=
    hsumA.add hsumB
  have hmain : (∫ omega, decomposition (run ell omega) ell u ∂runLaw T) ≤
      (∑ j ∈ A, Bj j) + (∑ j ∈ B, aj j) + 2 * K * T * eta K T 1 := by
    calc (∫ omega, decomposition (run ell omega) ell u ∂runLaw T)
        ≤ ∫ omega, ((∑ j ∈ A,
            regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) +
          (∑ j ∈ B, (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
            eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ))) +
          stabilityMinusCredit (run ell omega) ell) ∂runLaw T :=
          integral_mono h12.2.1 (hAB.add h48i)
            (fun omega => pointwise_split hK hT ell hell u omega P)
      _ = (∑ j ∈ A, ∫ omega,
            regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true ∂runLaw T) +
          (∑ j ∈ B, ∫ omega, (regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true -
            eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)) ∂runLaw T) +
          ∫ omega, stabilityMinusCredit (run ell omega) ell ∂runLaw T := by
          rw [integral_add hAB h48i, integral_add hsumA hsumB,
            integral_finsetSum _ (fun j hj => (hAint j hj).1),
            integral_finsetSum _ (fun j hj => (hBint j hj).1)]
      _ ≤ (∑ j ∈ A, Bj j) + (∑ j ∈ B, aj j) + 2 * K * T * eta K T 1 := by
          gcongr with j hj j hj
          · exact (hAint j hj).2
          · exact (hBint j hj).2
  rw [h12.2.2]
  refine hmain.trans ?_
  have hr2 : r ^ 2 = (K : ℝ) * T := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = ((S + 1 : ℕ) : ℝ) := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have heta_r : eta K T 1 * r = LL := by
    have h := hKTeta
    rw [← hr2] at h
    have : r * (eta K T 1 * r - LL) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hQ0 : 0 ≤ Q := by rw [hQsr]; positivity
  -- bound 1
  have b1 : (∑ j ∈ A, Bj j) ≤ 2 * C2 * Q * LL ^ 4 := by
    have hterm : ∀ j ∈ A, Bj j ≤ 2 * C2 * Q * LL ^ 3 := by
      intro j hjA
      have hPj : P j := (Finset.mem_filter.mp hjA).2
      have he := small_eta (K := K) (T := T) hPj
      rw [hBj]; dsimp only
      have : eta K T j * K * T * LL ^ 2 ≤ Q * LL ^ 3 := by
        calc eta K T j * K * T * LL ^ 2 ≤ (s * eta K T 1) * K * T * LL ^ 2 := by
              have : (0:ℝ) ≤ K := by positivity
              have : (0:ℝ) ≤ T := by positivity
              gcongr
          _ = s * (K * T * eta K T 1) * LL ^ 2 := by ring
          _ = s * (LL * r) * LL ^ 2 := by rw [hKTeta]
          _ = Q * LL ^ 3 := by rw [hQsr]; ring
      nlinarith
    calc (∑ j ∈ A, Bj j) ≤ ∑ _j ∈ A, 2 * C2 * Q * LL ^ 3 := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * (2 * C2 * Q * LL ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ LL * (2 * C2 * Q * LL ^ 3) := by
          apply mul_le_mul_of_nonneg_right (card_small hK hT hS) (by positivity)
      _ = 2 * C2 * Q * LL ^ 4 := by ring
  -- bound 2
  have b2 : (∑ j ∈ B, aj j) ≤ Q := by
    have hls := large_sum (S := S) hK hT
    have hrw : (∑ j ∈ B, aj j) = 3 * ((S + 1 : ℕ) : ℝ) * lT *
        ∑ j ∈ B, 1 / eta K T j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [haj]; dsimp only; ring
    rw [hrw]
    have hc0 : 0 ≤ 3 * ((S + 1 : ℕ) : ℝ) * lT := by positivity
    calc 3 * ((S + 1 : ℕ) : ℝ) * lT * ∑ j ∈ B, 1 / eta K T j
        ≤ 3 * ((S + 1 : ℕ) : ℝ) * lT * (2 / (s * eta K T 1)) :=
          mul_le_mul_of_nonneg_left hls hc0
      _ = 6 * (s * r) * (lT / LL) := by
          rw [← hs2, ← heta_r]
          have : 0 < s := by linarith
          field_simp
          norm_num
      _ ≤ 6 * (s * r) * (1 / 8) := by
          have h8 : lT / LL ≤ 1 / 8 := by rw [div_le_iff₀ hLpos]; linarith
          exact mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ Q := by rw [hQsr]; nlinarith [mul_pos (by linarith : (0:ℝ) < s) hr0]
  -- bound 3
  have b3 : 2 * (K : ℝ) * T * eta K T 1 ≤ 2 * LL * Q := by
    have : 2 * (K : ℝ) * T * eta K T 1 = 2 * (LL * r) := by rw [← hKTeta]; ring
    rw [this, hQsr]; nlinarith [mul_nonneg (mul_nonneg hLpos.le hr0.le) (sub_nonneg.mpr hs1)]
  have hL9 : LL ≤ 9 * lT := by linarith
  have hlT1 : 1 ≤ lT := hlT.le
  have hl4 : 1 ≤ lT ^ 4 := one_le_pow₀ hlT1
  have hLl4 : LL ^ 4 ≤ 6561 * lT ^ 4 := by
    calc LL ^ 4 ≤ (9 * lT) ^ 4 := by gcongr
      _ = 6561 * lT ^ 4 := by ring
  have hLl : LL ≤ 9 * lT ^ 4 := by
    have : lT ≤ lT ^ 4 := by
      calc lT = lT ^ 1 := (pow_one _).symm
        _ ≤ lT ^ 4 := pow_le_pow_right₀ hlT1 (by norm_num)
    linarith
  calc (∑ j ∈ A, Bj j) + (∑ j ∈ B, aj j) + 2 * K * T * eta K T 1
      ≤ 2 * C2 * Q * LL ^ 4 + Q + 2 * LL * Q := by linarith
    _ = Q * (2 * C2 * LL ^ 4 + 1 + 2 * LL) := by ring
    _ ≤ Q * ((13122 * C2 + 19) * lT ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hQ0
        have e1 : 2 * C2 * LL ^ 4 ≤ 13122 * C2 * lT ^ 4 := by nlinarith
        linarith
    _ = (13122 * C2 + 19) * Q * lT ^ 4 := by ring
