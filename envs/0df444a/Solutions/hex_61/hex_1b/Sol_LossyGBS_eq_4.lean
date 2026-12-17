-- Prove2me | solution 1 for LossyGBS.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:30:47.637376+00:00
-- url     : https://prove2.me/submissions/bc8a6f48-2728-4cf7-90eb-09754ad9fbbd

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair

open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

open LossyGBS

private lemma pw_nonneg (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : 0 ≤ poissonWeight x t := by
  unfold poissonWeight
  positivity

private lemma pw_sum_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    ∑ t ∈ Finset.range N, poissonWeight x t ≤ 1 := by
  unfold poissonWeight
  have h := Real.sum_le_exp_of_nonneg hx N
  calc ∑ t ∈ Finset.range N, Real.exp (-x) * x ^ t / (t.factorial : ℝ)
      = Real.exp (-x) * ∑ t ∈ Finset.range N, x ^ t / (t.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
    _ ≤ Real.exp (-x) * Real.exp x := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma pw_le_one (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : poissonWeight x t ≤ 1 := by
  have h := pw_sum_le x hx (t + 1)
  have hle : poissonWeight x t ≤ ∑ s ∈ Finset.range (t + 1), poissonWeight x s :=
    Finset.single_le_sum (fun s _ => pw_nonneg x hx s) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  linarith

/-- the Poisson product weight of a configuration `n` at intensities `|α_m|²` -/
private noncomputable def gw {M : ℕ} (α : Fin M → ℂ) (n : Fin M → ℕ) : ℝ :=
  ∏ m, poissonWeight (‖α m‖ ^ 2) (n m)

private lemma gw_nonneg {M : ℕ} (α : Fin M → ℂ) (n : Fin M → ℕ) : 0 ≤ gw α n :=
  Finset.prod_nonneg (fun m _ => pw_nonneg _ (by positivity) _)

private lemma gw_le_one {M : ℕ} (α : Fin M → ℂ) (n : Fin M → ℕ) : gw α n ≤ 1 :=
  Finset.prod_le_one (fun m _ => pw_nonneg _ (by positivity) _)
    (fun m _ => pw_le_one _ (by positivity) _)

private lemma gw_sum_le {M : ℕ} (α : Fin M → ℂ) (s : Finset (Fin M → ℕ)) :
    ∑ n ∈ s, gw α n ≤ 1 := by
  set N : ℕ := s.sup (fun n => Finset.univ.sup n) + 1 with hN
  have hsub : s ⊆ Fintype.piFinset (fun _ : Fin M => Finset.range N) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro m
    rw [Finset.mem_range, hN]
    have h1 : n m ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ m)
    have h2 : Finset.univ.sup n ≤ s.sup (fun n => Finset.univ.sup n) :=
      Finset.le_sup (f := fun n => Finset.univ.sup n) hn
    omega
  calc ∑ n ∈ s, gw α n
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin M => Finset.range N), gw α n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => gw_nonneg α n)
    _ = ∏ m, ∑ t ∈ Finset.range N, poissonWeight (‖α m‖ ^ 2) t := by
        unfold gw
        exact Finset.sum_prod_piFinset (Finset.range N) (fun m t => poissonWeight (‖α m‖ ^ 2) t)
    _ ≤ 1 := Finset.prod_le_one (fun m _ => Finset.sum_nonneg (fun t _ => pw_nonneg _ (by positivity) t))
        (fun m _ => pw_sum_le _ (by positivity) N)

private lemma gw_cont {M : ℕ} (n : Fin M → ℕ) : Continuous (fun α : Fin M → ℂ => gw α n) := by
  unfold gw poissonWeight
  fun_prop

private lemma gw_int {M : ℕ} (μ : Measure (Fin M → ℂ)) [IsProbabilityMeasure μ] (n : Fin M → ℕ) :
    Integrable (fun α => gw α n) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (gw_cont n).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun α => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (gw_nonneg α n)]
  exact gw_le_one α n

/-- the coordinate swap `n_i : a ↔ 1`, `n_k : b ↔ 1` -/
private def sw {M : ℕ} (i k : Fin M) (a b : ℕ) (n : Fin M → ℕ) : Fin M → ℕ :=
  fun m => if m = i then Equiv.swap a 1 (n m) else if m = k then Equiv.swap b 1 (n m) else n m

private lemma sw_invol {M : ℕ} (i k : Fin M) (a b : ℕ) : Function.Involutive (sw i k a b) := by
  intro n
  funext m
  unfold sw
  by_cases hmi : m = i
  · simp [hmi]
  · by_cases hmk : m = k
    · subst hmk
      simp [hmi]
    · simp [hmi, hmk]

private lemma prod_split {M : ℕ} (i k : Fin M) (hik : i ≠ k) (f : Fin M → ℝ) :
    ∏ m, f m = f i * (f k * ∏ m ∈ (Finset.univ.erase i).erase k, f m) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)]

private lemma gw_split {M : ℕ} (i k : Fin M) (hik : i ≠ k) (α : Fin M → ℂ) (n : Fin M → ℕ) :
    gw α n = poissonWeight (‖α i‖ ^ 2) (n i) * (poissonWeight (‖α k‖ ^ 2) (n k) *
      ∏ m ∈ (Finset.univ.erase i).erase k, poissonWeight (‖α m‖ ^ 2) (n m)) := by
  unfold gw
  exact prod_split i k hik (fun m => poissonWeight (‖α m‖ ^ 2) (n m))

private lemma rest_sw {M : ℕ} (i k : Fin M) (a b : ℕ) (α : Fin M → ℂ) (n : Fin M → ℕ) :
    ∏ m ∈ (Finset.univ.erase i).erase k, poissonWeight (‖α m‖ ^ 2) (sw i k a b n m) =
      ∏ m ∈ (Finset.univ.erase i).erase k, poissonWeight (‖α m‖ ^ 2) (n m) := by
  refine Finset.prod_congr rfl (fun m hm => ?_)
  have hmk : m ≠ k := Finset.ne_of_mem_erase hm
  have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  simp [sw, hmi, hmk]

private lemma sw_i {M : ℕ} (i k : Fin M) (a b : ℕ) (n : Fin M → ℕ) :
    sw i k a b n i = Equiv.swap a 1 (n i) := by
  simp [sw]

private lemma sw_k {M : ℕ} (i k : Fin M) (hik : i ≠ k) (a b : ℕ) (n : Fin M → ℕ) :
    sw i k a b n k = Equiv.swap b 1 (n k) := by
  simp [sw, Ne.symm hik]

private lemma poisson_identity (I J : ℝ) :
    poissonWeight I 1 * poissonWeight J 1 - poissonWeight I 2 * poissonWeight J 0 -
        poissonWeight I 0 * poissonWeight J 2 =
      -(1 / 2) * Real.exp (-I - J) * (I - J) ^ 2 := by
  unfold poissonWeight
  rw [show -I - J = -I + -J by ring, Real.exp_add]
  simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, Nat.succ_eq_add_one]
  push_cast
  ring

theorem solution :
    (∀ I J : ℝ, 0 ≤ I → 0 ≤ J →
      poissonWeight I 1 * poissonWeight J 1 - poissonWeight I 2 * poissonWeight J 0 -
          poissonWeight I 0 * poissonWeight J 2 =
        -(1 / 2) * Real.exp (-I - J) * (I - J) ^ 2) ∧
    ∀ (M : ℕ) (μ : Measure (Fin M → ℂ)), IsProbabilityMeasure μ → ∀ i k : Fin M, i ≠ k →
      twoModeMarginal (classicalLaw μ) i k 1 1 - twoModeMarginal (classicalLaw μ) i k 2 0 -
          twoModeMarginal (classicalLaw μ) i k 0 2 ≤ 0 := by
  refine ⟨fun I J _ _ => poisson_identity I J, ?_⟩
  intro M μ hμ i k hik
  set Q := classicalLaw μ with hQ
  have hQg : ∀ n, Q n = ∫ α, gw α n ∂μ := fun n => rfl
  have hQnn : ∀ n, 0 ≤ Q n := fun n => integral_nonneg (fun α => gw_nonneg α n)
  have hQsum : Summable Q := by
    refine summable_of_sum_le (c := 1) (fun n => hQnn n) (fun s => ?_)
    calc ∑ n ∈ s, Q n = ∫ α, ∑ n ∈ s, gw α n ∂μ := by
          simp only [hQg]
          rw [integral_finsetSum s (fun n _ => gw_int μ n)]
      _ ≤ ∫ α, (1 : ℝ) ∂μ := by
          refine integral_mono (integrable_finsetSum s (fun n _ => gw_int μ n))
            (integrable_const 1) (fun α => gw_sum_le α s)
      _ = 1 := by simp
  -- reindexing a marginal through the swap
  have hre : ∀ a b : ℕ, twoModeMarginal Q i k a b =
      ∑' n, (if n i = 1 ∧ n k = 1 then Q (sw i k a b n) else 0) := by
    intro a b
    unfold twoModeMarginal
    rw [← (sw_invol i k a b).toPerm.tsum_eq]
    refine tsum_congr (fun n => ?_)
    have e1 : sw i k a b n i = a ↔ n i = 1 := by
      rw [sw_i, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have e2 : sw i k a b n k = b ↔ n k = 1 := by
      rw [sw_k i k hik, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    change (if sw i k a b n i = a ∧ sw i k a b n k = b then Q (sw i k a b n) else 0) = _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨e1.mp h1.1, e2.mp h1.2⟩ h2
    · exact absurd ⟨e1.mpr h2.1, e2.mpr h2.2⟩ h1
    · rfl
  have hsum_sw : ∀ a b : ℕ,
      Summable (fun n => if n i = 1 ∧ n k = 1 then Q (sw i k a b n) else 0) := by
    intro a b
    have hc : Summable (fun n => Q (sw i k a b n)) :=
      hQsum.comp_injective (sw_invol i k a b).injective
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hc
    · split_ifs
      · exact hQnn _
      · exact le_refl 0
    · split_ifs
      · exact le_refl _
      · exact hQnn _
  rw [hre 1 1, hre 2 0, hre 0 2]
  rw [← (hsum_sw 1 1).tsum_sub (hsum_sw 2 0), ← ((hsum_sw 1 1).sub (hsum_sw 2 0)).tsum_sub
    (hsum_sw 0 2)]
  refine tsum_nonpos (fun n => ?_)
  split_ifs with hn
  · obtain ⟨hni, hnk⟩ := hn
    have hI : Integrable (fun α => gw α (sw i k 1 1 n) - gw α (sw i k 2 0 n)) μ :=
      (gw_int μ _).sub (gw_int μ _)
    rw [hQg, hQg, hQg, ← integral_sub (gw_int μ _) (gw_int μ _),
      ← integral_sub hI (gw_int μ _)]
    refine integral_nonpos (fun α => ?_)
    simp only [Pi.sub_apply]
    rw [gw_split i k hik α (sw i k 1 1 n), gw_split i k hik α (sw i k 2 0 n),
      gw_split i k hik α (sw i k 0 2 n), rest_sw, rest_sw, rest_sw, sw_i, sw_i, sw_i,
      sw_k i k hik, sw_k i k hik, sw_k i k hik, hni, hnk]
    simp only [Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_right]
    set R := ∏ m ∈ (Finset.univ.erase i).erase k, poissonWeight (‖α m‖ ^ 2) (n m) with hR
    have hRnn : 0 ≤ R := Finset.prod_nonneg (fun m _ => pw_nonneg _ (by positivity) _)
    have key := poisson_identity (‖α i‖ ^ 2) (‖α k‖ ^ 2)
    have hneg : -(1 / 2) * Real.exp (-(‖α i‖ ^ 2) - ‖α k‖ ^ 2) * (‖α i‖ ^ 2 - ‖α k‖ ^ 2) ^ 2 ≤ 0 := by
      have h1 : 0 ≤ Real.exp (-(‖α i‖ ^ 2) - ‖α k‖ ^ 2) * (‖α i‖ ^ 2 - ‖α k‖ ^ 2) ^ 2 := by
        positivity
      nlinarith
    have hfact : poissonWeight (‖α i‖ ^ 2) 1 * (poissonWeight (‖α k‖ ^ 2) 1 * R) -
        poissonWeight (‖α i‖ ^ 2) 2 * (poissonWeight (‖α k‖ ^ 2) 0 * R) -
        poissonWeight (‖α i‖ ^ 2) 0 * (poissonWeight (‖α k‖ ^ 2) 2 * R) =
        R * (poissonWeight (‖α i‖ ^ 2) 1 * poissonWeight (‖α k‖ ^ 2) 1 -
          poissonWeight (‖α i‖ ^ 2) 2 * poissonWeight (‖α k‖ ^ 2) 0 -
          poissonWeight (‖α i‖ ^ 2) 0 * poissonWeight (‖α k‖ ^ 2) 2) := by ring
    rw [hfact, key]
    exact mul_nonpos_of_nonneg_of_nonpos hRnn hneg
  · simp
