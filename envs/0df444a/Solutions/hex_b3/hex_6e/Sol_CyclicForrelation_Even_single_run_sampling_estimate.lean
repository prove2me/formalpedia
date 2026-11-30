-- Prove2me | solution 1 for CyclicForrelation.Even.single_run_sampling_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:37.402484+00:00
-- url     : https://prove2.me/submissions/c61e24f5-0b49-4820-b41d-7013cd34c4be

import Theorems.hex_cc.hex_88.Thm_CyclicForrelation_Even_trace_expansion
import Theorems.hex_85.hex_c8.Thm_CyclicForrelation_Even_cartesian_second_moment
import Theorems.hex_ca.hex_ec.Thm_CyclicForrelation_Even_conditional_second_moment
import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even.Aux_single_run

theorem getD_flatMap {β γ : Type} (q : ℕ) (g : β → List γ) (hg : ∀ b, (g b).length = q)
    (d : γ) : ∀ (l : List β) (j : ℕ) (hj : j < l.length) (i : ℕ) (hi : i < q),
      (l.flatMap g).getD (j * q + i) d = (g l[j]).getD i d
  | [], j, hj, _, _ => by simp at hj
  | b :: l, 0, _, i, hi => by
      rw [List.flatMap_cons]
      simp only [List.getD_eq_getElem?_getD, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hg]; exact hi)]
  | b :: l, j + 1, hj, i, hi => by
      rw [List.flatMap_cons]
      have hj' : j < l.length := by simp at hj; omega
      have ih := getD_flatMap q g hg d l j hj' i hi
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.getElem?_append_right (by rw [hg]; nlinarith)]
      rw [hg]
      have : (j + 1) * q + i - q = j * q + i := by rw [add_mul, one_mul]; omega
      rw [this, ih]
      simp

theorem query_answer {n k q : ℕ} (X : SampleArray n k q) (f : Fin k × Cube n → Bool)
    (j : Fin k) (i : Fin q) :
    ((sampleQueries X).map f).getD (j.val * q + i.val) false = f (j, X j i) := by
  unfold sampleQueries
  rw [List.map_flatMap]
  rw [getD_flatMap q _ (by intro b; simp) false (List.finRange k) j.val (by simp) i.val i.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem run_eq {n k q : ℕ} (f : Fin k × Cube n → Bool) (X : SampleArray n k q) :
    runAlgorithm (samplingAlgorithm n k q) f X = cartesianEstimator (fun j x => f (j, x)) X := by
  show samplePostprocess X ((sampleQueries X).map f) = _
  unfold samplePostprocess cartesianEstimator cycleKernel
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [query_answer]

theorem cycleNext_injective {k : ℕ} : Function.Injective (cycleNext (k := k)) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [cycleNext] at h'
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  by_cases h1 : a.val + 1 = k <;> by_cases h2 : b.val + 1 = k
  · omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'; omega
  · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'; omega

theorem indep_card {k : ℕ} (S : Finset (Fin k)) (h : CycleIndependent S) : 2 * S.card ≤ k := by
  classical
  have hd : Disjoint S (S.image cycleNext) := by
    rw [Finset.disjoint_left]
    intro a ha hai
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.1 hai
    exact h b hbS ha
  have h1 := Finset.card_union_of_disjoint hd
  rw [Finset.card_image_of_injective _ cycleNext_injective] at h1
  have h2 : (S ∪ S.image cycleNext).card ≤ k := by
    calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  omega

set_option maxHeartbeats 1000000 in
/-- Numerical core: the variance bound is at most ε²/8. -/
theorem variance_numeric (n k : ℕ) (hk : 4 ≤ k) (heven : Even k) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (q : ℕ) (hq16 : 16 * samplingScale n k ε ≤ (q : ℝ))
    (hqN : q < cubeSize n) (f : OracleTuple n k) :
    (cubeSize n : ℝ) ^ ((k : ℝ) - 2) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
          conditionalSecondMoment f S / (q : ℝ) ^ S.card ≤ ε ^ 2 / 8 := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hkm : k = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  set N : ℝ := (cubeSize n : ℝ) with hNdef
  have hN : 0 < N := by
    have : 0 < cubeSize n := by unfold cubeSize; positivity
    rw [hNdef]; exact_mod_cast this
  have hs_pos : 0 < samplingScale n k ε := by
    unfold samplingScale
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hε _)
  set Q : ℝ := (q : ℝ) with hQdef
  have hQ : 0 < Q := by linarith
  have hQN : Q ≤ N := by rw [hQdef, hNdef]; exact_mod_cast hqN.le
  set ρ : ℝ := N / Q with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hQ]; linarith
  set u : ℝ := ρ ^ m / N with hu
  have hu0 : 0 ≤ u := by positivity
  -- u ≤ ε²/16^m
  have hkR : (k : ℝ) = 2 * m := by rw [hkm]; push_cast; ring
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have e1 : (N ^ (1 - 2 / (k : ℝ))) ^ m = N ^ (m - 1) := by
    have c1 : (1 - 2 / (k : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, hkR]
      field_simp
    rw [← Real.rpow_natCast (N ^ (1 - 2 / (k : ℝ))) m, ← Real.rpow_mul hN.le, c1,
      Real.rpow_natCast]
  have e2 : (ε ^ (-4 / (k : ℝ))) ^ m = (ε ^ 2)⁻¹ := by
    have c2 : (-4 / (k : ℝ)) * (m : ℝ) = -2 := by rw [hkR]; field_simp; ring
    rw [← Real.rpow_natCast (ε ^ (-4 / (k : ℝ))) m, ← Real.rpow_mul hε.le, c2,
      Real.rpow_neg hε.le, Real.rpow_two]
  have hQm : (16 : ℝ) ^ m * N ^ (m - 1) * (ε ^ 2)⁻¹ ≤ Q ^ m := by
    have h := pow_le_pow_left₀ (by positivity) hq16 m
    unfold samplingScale at h
    rw [mul_pow, mul_pow, e1, e2] at h
    rw [mul_assoc]; exact h
  have hNm : N ^ m = N * N ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hu_eq : u = N ^ (m - 1) / Q ^ m := by
    rw [hu, hρ, div_pow, hNm]; field_simp
  have h16 : (0 : ℝ) < 16 ^ m := by positivity
  have hub : u * 16 ^ m ≤ ε ^ 2 := by
    rw [hu_eq]
    have hQm' : 0 < Q ^ m := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hQm']
    have := mul_le_mul_of_nonneg_left hQm (sq_nonneg ε)
    have hε2 : ε ^ 2 * ((16 : ℝ) ^ m * N ^ (m - 1) * (ε ^ 2)⁻¹) = 16 ^ m * N ^ (m - 1) := by
      field_simp
    nlinarith
  -- each term ≤ u + u^2
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
      N ^ ((k : ℝ) - 2) * (conditionalSecondMoment f S / Q ^ S.card) ≤ u + u ^ 2 := by
    intro S hS
    have hSne : S.Nonempty := (Finset.mem_filter.1 hS).2
    have hcm := conditional_second_moment n k hk ⟨m, hm⟩ f S hSne
    set r := S.card with hr
    have hr1 : 1 ≤ r := Finset.card_pos.2 hSne
    have hrk : r ≤ k := by
      calc r ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    have hQr : 0 < Q ^ r := by positivity
    have hNk : 0 ≤ N ^ ((k : ℝ) - 2) := by positivity
    by_cases hind : CycleIndependent S
    · have hb := hcm.1 hind
      have hr2 : r ≤ m := by have := indep_card S hind; omega
      calc N ^ ((k : ℝ) - 2) * (conditionalSecondMoment f S / Q ^ r)
          ≤ N ^ ((k : ℝ) - 2) * (N ^ ((r : ℝ) - (k : ℝ) + 1) / Q ^ r) := by
            gcongr
        _ = ρ ^ r / N := by
            rw [← mul_div_assoc, ← Real.rpow_add hN]
            have : (k : ℝ) - 2 + ((r : ℝ) - (k : ℝ) + 1) = (r : ℝ) - 1 := by ring
            rw [this, Real.rpow_sub hN, Real.rpow_natCast, Real.rpow_one, hρ, div_pow]
            all_goals field_simp
        _ ≤ ρ ^ m / N := by
            gcongr
            all_goals (first | exact hr2 | exact pow_le_pow_right₀ hρ1 hr2)
        _ ≤ u + u ^ 2 := by rw [← hu]; nlinarith
    · have hb := hcm.2 hind
      calc N ^ ((k : ℝ) - 2) * (conditionalSecondMoment f S / Q ^ r)
          = ρ ^ r / N ^ 2 := by
            rw [hb, ← mul_div_assoc, ← Real.rpow_add hN]
            have : (k : ℝ) - 2 + ((r : ℝ) - (k : ℝ)) = (r : ℝ) - 2 := by ring
            rw [this, Real.rpow_sub hN, Real.rpow_natCast, Real.rpow_two, hρ, div_pow]
            all_goals field_simp
        _ ≤ ρ ^ (2 * m) / N ^ 2 := by
            gcongr
            all_goals (first | omega | exact pow_le_pow_right₀ hρ1 (by omega))
        _ = u ^ 2 := by rw [hu, pow_mul, div_pow]; ring
        _ ≤ u + u ^ 2 := by linarith
  rw [Finset.mul_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
        N ^ ((k : ℝ) - 2) * (conditionalSecondMoment f S / Q ^ S.card)
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty), (u + u ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty)).card * (u + u ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ m * (u + u ^ 2) := by
        gcongr
        have hc : ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty)).card ≤ 4 ^ m := by
          calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_le_univ _
            _ = 2 ^ k := by simp
            _ = 4 ^ m := by rw [hkm, pow_mul]; norm_num
        exact_mod_cast hc
    _ ≤ ε ^ 2 / 8 := by
        have h4 : (4 : ℝ) ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
        have h16m : (16 : ℝ) ≤ 4 ^ m := by
          calc (16 : ℝ) = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm2
        have hu1 : u ≤ 1 := by
          have : (1 : ℝ) ≤ 16 ^ m := one_le_pow₀ (by norm_num)
          nlinarith
        have hu2 : u ^ 2 ≤ u := by nlinarith
        -- 4^m * u ≤ ε² / 4^m ≤ ε²/16
        have h1 : (4 : ℝ) ^ m * u * 4 ^ m ≤ ε ^ 2 := by nlinarith
        have h2 : (4 : ℝ) ^ m * u ≤ ε ^ 2 / 16 := by
          rw [le_div_iff₀ (by norm_num)]
          have h4p : (0 : ℝ) ≤ 4 ^ m * u := by positivity
          nlinarith
        nlinarith

end CyclicForrelation.Even.Aux_single_run

open CyclicForrelation.Even CyclicForrelation.Even.Aux_single_run MeasureTheory

theorem solution (n k : ℕ) (hk : 4 ≤ k) (heven : Even k) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hq : ⌈16 * samplingScale n k ε⌉₊ < cubeSize n) :
    Estimates (samplingAlgorithm n k ⌈16 * samplingScale n k ε⌉₊) (traceTarget n k) ε (3 / 4) := by
  classical
  set q := ⌈16 * samplingScale n k ε⌉₊ with hqdef
  have hq16 : 16 * samplingScale n k ε ≤ (q : ℝ) := Nat.le_ceil _
  have hN : (0 : ℝ) < (cubeSize n : ℝ) := by
    have : 0 < cubeSize n := by unfold cubeSize; positivity
    exact_mod_cast this
  have hs_pos : 0 < samplingScale n k ε := by
    unfold samplingScale
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hε _)
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  intro f
  set g : OracleTuple n k := fun j x => f (j, x) with hg
  have htarget : traceTarget n k f = cyclicSum g := trace_expansion n k (by omega) g
  set D : SampleArray n k q → ℝ := fun X => cartesianEstimator g X - cyclicSum g with hD
  have hvar := cartesian_second_moment n k q (by omega) hq1 g
  have hnum := variance_numeric n k hk heven ε hε hε1 q hq16 hq g
  set C : ℝ := (Fintype.card (SampleArray n k q) : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have hsum : ∑ X, D X ^ 2 ≤ C * (ε ^ 2 / 8) := by
    have := hvar.trans hnum
    rw [div_le_iff₀ hCpos] at this
    linarith
  -- Chebyshev: few bad arrays
  set bad := (Finset.univ : Finset (SampleArray n k q)).filter (fun X => ε < |D X|) with hbad
  have hbadcard : (bad.card : ℝ) * ε ^ 2 ≤ C * (ε ^ 2 / 8) := by
    calc (bad.card : ℝ) * ε ^ 2 = ∑ X ∈ bad, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ X ∈ bad, D X ^ 2 := by
          refine Finset.sum_le_sum (fun X hX => ?_)
          have h := (Finset.mem_filter.1 hX).2
          have : ε ^ 2 ≤ |D X| ^ 2 := pow_le_pow_left₀ hε.le h.le 2
          rwa [sq_abs] at this
      _ ≤ ∑ X, D X ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hsum
  have hbad8 : (bad.card : ℝ) ≤ C / 8 := by
    have he2 : 0 < ε ^ 2 := by positivity
    nlinarith
  set good := (Finset.univ : Finset (SampleArray n k q)).filter (fun X => |D X| ≤ ε) with hgood
  have hgc : (good.card : ℝ) + bad.card = C := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (SampleArray n k q))) (fun X => |D X| ≤ ε)
    rw [hC, Finset.card_univ] at *
    have h2 : ((Finset.univ : Finset (SampleArray n k q)).filter (fun X => ¬ |D X| ≤ ε)) = bad := by
      rw [hbad]; congr 1; funext X; simp [not_le]
    rw [h2] at this
    exact_mod_cast this
  -- the event
  have hev : ∀ X : SampleArray n k q,
      (|runAlgorithm (samplingAlgorithm n k q) f X - traceTarget n k f| ≤ ε) ↔ X ∈ good := by
    intro X
    rw [hgood, Finset.mem_filter, htarget, run_eq]
    simp [hD, g]
  have hset : {s : SampleArray n k q |
      |runAlgorithm (samplingAlgorithm n k q) f s - traceTarget n k f| ≤ ε} =
      (↑good : Set (SampleArray n k q)) := by
    ext X
    exact hev X
  refine ⟨?_, ?_⟩
  · change MeasurableSet {s : SampleArray n k q |
      |runAlgorithm (samplingAlgorithm n k q) f s - traceTarget n k f| ≤ ε}
    exact (Set.toFinite _).measurableSet
  · change ENNReal.ofReal (3 / 4) ≤ (sampleLaw n k q).toMeasure {s : SampleArray n k q |
      |runAlgorithm (samplingAlgorithm n k q) f s - traceTarget n k f| ≤ ε}
    rw [hset]
    unfold sampleLaw
    rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet]
    have hcard : ∀ [inst : Fintype ↥(good : Set (SampleArray n k q))],
        @Fintype.card _ inst = good.card := by
      intro inst; convert Fintype.card_coe good <;> simp
    rw [hcard]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
    apply ENNReal.ofReal_le_ofReal
    rw [← hC, le_div_iff₀ hCpos]
    linarith
