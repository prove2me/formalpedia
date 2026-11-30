-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:07:29.430981+00:00
-- url     : https://prove2.me/submissions/7ac884f8-1470-4e58-aaed-cdfaa44f547a

import Theorems.hex_e3.hex_d5.Thm_SwitchingRegret_Dyadic_lemma_4_7
import Theorems.hex_f9.hex_78.Thm_SwitchingRegret_Dyadic_epoch_transfer
import Theorems.hex_39.hex_37.Thm_SwitchingRegret_Dyadic_run_epoch_agree
import Theorems.hex_a7.hex_e6.Thm_SwitchingRegret_Dyadic_run_epoch_structure
import Theorems.hex_80.hex_be.Thm_SwitchingRegret_Dyadic_run_measurable
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.L48
open SwitchingRegret.Dyadic

instance L48_uniform01_prob : IsProbabilityMeasure uniform01 := by
  constructor; simp [uniform01, Real.volume_Ioo]

instance L48_epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

instance L48_runLaw_prob (T : ℕ) : IsProbabilityMeasure (runLaw T) := by
  unfold runLaw; infer_instance

lemma L48_rho_mem {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (htau : tau ≤ T) : rho ell j tau xi ∈ Finset.Icc tau T := by
  unfold rho
  simp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.mem_Icc.mpr ⟨htau, le_rfl⟩

lemma L48_contCredit_abs_le {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T)
    (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T) (n : ℕ) (hn : n ≤ T) :
    |continuationCredit ell j tau xi n| ≤ T := by
  unfold continuationCredit
  calc _ ≤ ∑ t ∈ Finset.Icc tau n,
        |creditSample (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.Icc tau n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro t ht
        have ht' : t ∈ Finset.Icc tau T := by
          simp only [Finset.mem_Icc] at ht ⊢; omega
        have h := cont_invariants hK hT ell hell j tau hj htau xi t ht'
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2
    _ = ((Finset.Icc tau n).card : ℝ) := by simp
    _ ≤ T := by
        have : (Finset.Icc tau n).card ≤ T := by
          simp only [Finset.mem_Icc] at htau; rw [Nat.card_Icc]; omega
        exact_mod_cast this

lemma L48_negCredit_nonneg {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ)
    (xi : EpochSeed T) : 0 ≤ negativeCredit ell j tau xi := by
  unfold negativeCredit
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma L48_negCredit_ge {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ)
    (xi : EpochSeed T) (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    -continuationCredit ell j tau xi n ≤ negativeCredit ell j tau xi := by
  unfold negativeCredit
  refine le_trans (le_max_right 0 _) (Finset.le_max' _ _ ?_)
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn)

lemma L48_negCredit_le {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T)
    (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T) :
    negativeCredit ell j tau xi ≤ T := by
  unfold negativeCredit
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with h | h
  · subst h; positivity
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    have h1 := L48_contCredit_abs_le hK hT ell hell j tau hj htau xi n (Finset.mem_Icc.mp hn).2
    exact max_le (by positivity) (le_trans (neg_le_abs _) h1)

lemma L48_epochStart_pos {K T : ℕ} (R : Trajectory K T) (j : ℕ) (h : epochStart R j ≤ T) :
    1 ≤ epochStart R j := by
  unfold epochStart at h ⊢
  split_ifs with hne
  · have := Finset.min'_mem _ hne
    unfold epochRounds at this
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).1
  · rw [dif_neg hne] at h; omega

lemma L48_epochStart_empty {K T : ℕ} (R : Trajectory K T) (j : ℕ) (h : epochRounds R j = ∅) :
    epochStart R j = T + 1 := by
  unfold epochStart
  rw [dif_neg]
  rw [h]; simp

/-- For a reached epoch, the epoch credit is a continuation credit at the stopping round. -/
lemma L48_epochCredit_eq {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) (hreach : epochStart (run ell omega) j ≤ T) :
    epochCredit (run ell omega) ell j =
      continuationCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j))
        (rho ell j (epochStart (run ell omega) j) (omega (timeKey T j))) := by
  obtain ⟨_, h2⟩ := run_epoch_agree hK hT ell hell omega j hj
  obtain ⟨hrounds, hagree⟩ := h2 hreach
  unfold epochCredit continuationCredit
  rw [← hrounds]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hagree t ht]

lemma L48_epochCredit_bounds {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) (hreach : epochStart (run ell omega) j ≤ T) :
    -negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)) ≤
        epochCredit (run ell omega) ell j ∧
      |epochCredit (run ell omega) ell j| ≤ T := by
  rw [L48_epochCredit_eq hK hT ell hell omega j hj hreach]
  have htau : epochStart (run ell omega) j ∈ Finset.Icc 1 T :=
    Finset.mem_Icc.mpr ⟨L48_epochStart_pos _ j hreach, hreach⟩
  have hrho := L48_rho_mem ell j (epochStart (run ell omega) j) (omega (timeKey T j)) hreach
  refine ⟨?_, L48_contCredit_abs_le hK hT ell hell j _ hj htau _ _ (Finset.mem_Icc.mp hrho).2⟩
  have := L48_negCredit_ge ell j _ (omega (timeKey T j)) _ hrho
  linarith

lemma L48_geom {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 (M + 1), eta K T j = 2 * ∑ j ∈ Finset.Icc 1 M, eta K T j + eta K T 1 := by
  have hdbl := (constants_facts hK hT).2.2.2.2.2.2.2.1
  have key : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, eta K T j + eta K T 1 = eta K T (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), hdbl (M + 1) (by omega), ← ih]
      ring
  rw [Finset.sum_Icc_succ_top (by omega), ← key M]
  ring

end SwitchingRegret.Dyadic.L48

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L48

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) :
    Integrable (fun omega : RunSeed T => stabilityMinusCredit (run ell omega) ell) (runLaw T) ∧
      (∫ omega, stabilityMinusCredit (run ell omega) ell ∂runLaw T) ≤ 2 * K * T * eta K T 1 := by
  have hcf := constants_facts hK hT
  have heta_pos : ∀ j, 0 < eta K T j := hcf.2.2.2.2.2.1
  set c : ℝ := (K : ℝ) * T with hc
  have hc0 : 0 ≤ c := by positivity
  -- the per-epoch functions
  let G : ℕ → ℕ → EpochSeed T → ℝ := fun j tau xi => negativeCredit ell j tau xi - c * eta K T j
  let Ψ : ℕ → RunSeed T → ℝ := fun j omega =>
    if epochStart (run ell omega) j ≤ T then
      G j (epochStart (run ell omega) j) (omega (timeKey T j)) else 0
  have htr : ∀ j ∈ Finset.Icc 1 T, Integrable (Ψ j) (runLaw T) ∧ ∫ omega, Ψ j omega ∂runLaw T ≤ 0 := by
    intro j hj
    have hGm : ∀ tau ∈ Finset.Icc 1 T, Measurable (G j tau) := by
      intro tau _
      exact ((cont_measurable (T := T) ell (fun _ => (0 : Fin K)) j tau).2.2.2.2.2.2.2.1).sub_const _
    have hGb : ∃ M : ℝ, ∀ tau ∈ Finset.Icc 1 T, ∀ xi, |G j tau xi| ≤ M := by
      refine ⟨T + c * eta K T j, fun tau htau xi => ?_⟩
      have h0 := L48_negCredit_nonneg ell j tau xi
      have h1 := L48_negCredit_le hK hT ell hell j tau hj htau xi
      have h2 : 0 ≤ c * eta K T j := mul_nonneg hc0 (heta_pos j).le
      simp only [G]
      rw [abs_le]; constructor <;> linarith
    have h := epoch_transfer hK hT ell hell j hj (G j) hGm hGb
    refine ⟨h.1, ?_⟩
    rw [h.2]
    apply integral_nonpos
    intro omega
    simp only [Pi.zero_apply]
    split_ifs with hreach
    · have htau : epochStart (run ell omega) j ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨L48_epochStart_pos _ j hreach, hreach⟩
      obtain ⟨hint, hle⟩ := lemma_4_7 hK hT ell hell j _ hj htau
      simp only [G]
      rw [integral_sub hint (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      rw [hc]; linarith
    · exact le_rfl
  -- pointwise bound
  have hpt : ∀ omega : RunSeed T, stabilityMinusCredit (run ell omega) ell ≤
      2 * K * T * eta K T 1 + ∑ j ∈ Finset.Icc 1 T, Ψ j omega := by
    intro omega
    obtain ⟨hN1, hNT, _, hreachN, hempty, hcomp⟩ := run_epoch_structure hK hT ell hell omega
    set N := numEpochs (run ell omega) with hN
    -- rewrite the Ψ-sum over reached epochs
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hNT
    have hΨsum : ∑ j ∈ Finset.Icc 1 T, Ψ j omega = ∑ j ∈ Finset.Icc 1 N,
        (negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)) -
          c * eta K T j) := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Ψ, G, if_pos (hreachN j hj)]
      · intro j _ hjN
        have := L48_epochStart_empty _ j (hempty j hjN)
        simp only [Ψ, this]; simp
    rw [hΨsum]
    clear_value N
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hNmem : M + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hNT⟩
    -- stability part
    have hstab : ∑ j ∈ Finset.Icc 1 (M + 1), eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)
        ≤ c * ∑ j ∈ Finset.Icc 1 (M + 1), eta K T j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hcard : ((epochRounds (run ell omega) j).card : ℝ) ≤ T := by
        have : (epochRounds (run ell omega) j).card ≤ T := by
          unfold epochRounds
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        exact_mod_cast this
      have := heta_pos j
      calc eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)
          ≤ eta K T j * K * T := by
            apply mul_le_mul_of_nonneg_left hcard; positivity
        _ = c * eta K T j := by rw [hc]; ring
    -- credit part
    have hcred : 4 * (c * ∑ j ∈ Finset.Icc 1 M, eta K T j) -
        negativeCredit ell (M + 1) (epochStart (run ell omega) (M + 1)) (omega (timeKey T (M + 1)))
        ≤ ∑ j ∈ Finset.Icc 1 (M + 1), epochCredit (run ell omega) ell j := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hlast := (L48_epochCredit_bounds hK hT ell hell omega (M + 1) hNmem
        (hreachN (M + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).1
      have hfirst : 4 * (c * ∑ j ∈ Finset.Icc 1 M, eta K T j) ≤
          ∑ j ∈ Finset.Icc 1 M, epochCredit (run ell omega) ell j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hjN : j ∈ Finset.Icc 1 (M + 1) := by
          simp only [Finset.mem_Icc] at hj ⊢; omega
        have := hcomp j hjN (by simp only [Finset.mem_Icc] at hj; omega)
        rw [hc]; linarith
      linarith
    -- the negative-credit sum dominates the last term
    have hneg : negativeCredit ell (M + 1) (epochStart (run ell omega) (M + 1))
          (omega (timeKey T (M + 1))) ≤
        ∑ j ∈ Finset.Icc 1 (M + 1),
          negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)) := by
      apply Finset.single_le_sum (f := fun j =>
        negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)))
      · intro j _; exact L48_negCredit_nonneg _ _ _ _
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hgeo := L48_geom hK hT M
    have hgeo' : c * ∑ j ∈ Finset.Icc 1 (M + 1), eta K T j =
        2 * (c * ∑ j ∈ Finset.Icc 1 M, eta K T j) + c * eta K T 1 := by
      rw [hgeo]; ring
    have hsplit : ∑ j ∈ Finset.Icc 1 (M + 1),
        (negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)) -
          c * eta K T j) =
        ∑ j ∈ Finset.Icc 1 (M + 1),
          negativeCredit ell j (epochStart (run ell omega) j) (omega (timeKey T j)) -
        c * ∑ j ∈ Finset.Icc 1 (M + 1), eta K T j := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit]
    unfold stabilityMinusCredit
    rw [← hN]
    have h2 : (2 : ℝ) * K * T * eta K T 1 = 2 * (c * eta K T 1) := by rw [hc]; ring
    rw [h2]
    linarith
  -- integrability of the left side
  have hmeas := (run_measurable (T := T) ell (fun _ => (0 : Fin K))).2.2.1
  have hbound : ∀ omega : RunSeed T, ‖stabilityMinusCredit (run ell omega) ell‖ ≤
      c * ∑ j ∈ Finset.Icc 1 T, eta K T j + (T : ℝ) * T := by
    intro omega
    obtain ⟨hN1, hNT, _, hreachN, _, _⟩ := run_epoch_structure hK hT ell hell omega
    set N := numEpochs (run ell omega) with hN
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hNT
    have hA0 : 0 ≤ ∑ j ∈ Finset.Icc 1 N, eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ) := by
      apply Finset.sum_nonneg; intro j _; have := heta_pos j; positivity
    have hA : ∑ j ∈ Finset.Icc 1 N, eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)
        ≤ c * ∑ j ∈ Finset.Icc 1 T, eta K T j := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ j ∈ Finset.Icc 1 N, c * eta K T j := by
            apply Finset.sum_le_sum; intro j _
            have hcard : ((epochRounds (run ell omega) j).card : ℝ) ≤ T := by
              have : (epochRounds (run ell omega) j).card ≤ T := by
                unfold epochRounds
                exact le_trans (Finset.card_filter_le _ _) (by simp)
              exact_mod_cast this
            have := heta_pos j
            calc eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)
                ≤ eta K T j * K * T := by
                  apply mul_le_mul_of_nonneg_left hcard; positivity
              _ = c * eta K T j := by rw [hc]; ring
        _ ≤ ∑ j ∈ Finset.Icc 1 T, c * eta K T j := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro j _ _; have := heta_pos j; positivity
    have hB : |∑ j ∈ Finset.Icc 1 N, epochCredit (run ell omega) ell j| ≤ (T : ℝ) * T := by
      calc _ ≤ ∑ j ∈ Finset.Icc 1 N, |epochCredit (run ell omega) ell j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 N, (T : ℝ) := by
            apply Finset.sum_le_sum; intro j hj
            exact (L48_epochCredit_bounds hK hT ell hell omega j (hsub hj) (hreachN j hj)).2
        _ = (N : ℝ) * T := by simp
        _ ≤ (T : ℝ) * T := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hNT) (by positivity)
    unfold stabilityMinusCredit
    rw [← hN, Real.norm_eq_abs]
    rw [abs_le] at hB ⊢
    constructor <;> linarith [hB.1, hB.2]
  have hint : Integrable (fun omega : RunSeed T => stabilityMinusCredit (run ell omega) ell)
      (runLaw T) :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hint2 : Integrable (fun omega => 2 * K * T * eta K T 1 + ∑ j ∈ Finset.Icc 1 T, Ψ j omega)
      (runLaw T) :=
    (integrable_const _).add (integrable_finsetSum _ (fun j hj => (htr j hj).1))
  calc (∫ omega, stabilityMinusCredit (run ell omega) ell ∂runLaw T)
      ≤ ∫ omega, (2 * K * T * eta K T 1 + ∑ j ∈ Finset.Icc 1 T, Ψ j omega) ∂runLaw T :=
        integral_mono hint hint2 hpt
    _ = 2 * K * T * eta K T 1 + ∑ j ∈ Finset.Icc 1 T, ∫ omega, Ψ j omega ∂runLaw T := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j hj => (htr j hj).1)),
          integral_finsetSum _ (fun j hj => (htr j hj).1), integral_const]
        simp
    _ ≤ 2 * K * T * eta K T 1 := by
        have : ∑ j ∈ Finset.Icc 1 T, ∫ omega, Ψ j omega ∂runLaw T ≤ 0 :=
          Finset.sum_nonpos (fun j hj => (htr j hj).2)
        linarith
