-- Prove2me | solution 1 for Gaps246.unit_cross_error_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:27:26.806068+00:00
-- url     : https://prove2.me/submissions/192cf75c-8413-4294-955d-245d46c85960

import Theorems.hex_58.hex_c4.Thm_Gaps246_finite_cross_majorant
import Theorems.hex_a4.hex_ce.Thm_Gaps246_primorial_reciprocal_totient_discrepancy
import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open scoped PrimeGaps
open Filter
/- Simplex compactness adapted from Axiom Math, PrimeGapsLib (Apache 2.0). -/
namespace EuclideanSpace
open scoped PrimeGaps
open Metric
theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    𝓡(k, s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed (𝓡(k, s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact (𝓡(k, s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace
private lemma prodBound (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i ≤ 1/2) :
    (∏ i ∈ s, (1+f i))-1 ≤ 2 * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    rw [prod_insert ha,sum_insert ha]
    have h := ih (by linarith [hf a])
    have h' : (∏ i ∈ s, (1+f i)) ≤ 2 := by linarith [hf a]
    nlinarith [mul_le_mul_of_nonneg_left h' (hf a)]

private lemma euler (X q : ℕ) (hq : 10000 ≤ q) :
    (∏ p ∈ Icc 1 X with p.Prime ∧ p.Coprime (primorial q),
      (1+((50:ℕ):ℝ)^2/((p:ℝ)-1)^2))-1 ≤ 10000 / (q:ℝ) := by
  have hq0 : 0 < (q:ℝ) := by positivity
  have tel (Y : ℕ) (hy : q ≤ Y) :
      (∑ p ∈ Ioc q Y, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) = 1 / (q:ℝ) - 1 / (Y:ℝ) := by
    induction Y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [show Ioc q (y+1) = insert (y+1) (Ioc q y) by ext; simp; omega, sum_insert (by simp),ih]
      push_cast
      rw [add_sub_cancel_right]
      ring
  have htail : (∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ))) ≤ 1 / (q:ℝ) := by
    by_cases h : q ≤ X
    · rw [tel X h]; exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty_of_le (by omega : X ≤ q), sum_empty]; positivity
  let P := (Icc 1 X).filter (fun p => p.Prime ∧ p.Coprime (primorial q))
  let f := fun p : ℕ => ((50:ℕ):ℝ)^2/((p:ℝ)-1)^2
  have hs : P ⊆ Ioc q X := by
    intro p hp
    obtain ⟨hb,hpr,hc⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hpr.one_lt.ne' (hc.eq_one_of_dvd (hpr.dvd_primorial_iff.mpr h))), (mem_Icc.mp hb).2⟩
  have hb : ∑ p ∈ P, f p ≤ 5000 / (q:ℝ) := by
    calc
      _ ≤ ∑ p ∈ Ioc q X, f p := sum_le_sum_of_subset_of_nonneg hs (by intros; unfold f; positivity)
      _ ≤ 5000 * ∑ p ∈ Ioc q X, (1 / ((p:ℝ)-1) - 1 / (p:ℝ)) := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have h1 := (mem_Ioc.mp hp).1
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
        have h3 : 0 < (p:ℝ)-1 := by linarith
        have h4 : 0 < (p:ℝ) := by linarith
        unfold f
        push_cast
        field_simp
        nlinarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 5000)).trans_eq (by ring)
  have hqr : (10000:ℝ) ≤ q := by exact_mod_cast hq
  have hhalf : 5000 / (q:ℝ) ≤ 1/2 := (div_le_iff₀ hq0).mpr (by linarith)
  exact (prodBound P f (fun _ => by unfold f; positivity) (hb.trans hhalf)).trans
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem solution (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (G : EuclideanSpace ℝ (Fin 50) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 50) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.massMain 50 N 0 (2*b) 0 G - PG246Weights.independentMass 50 N 0 (2*b) 0 G ≤
        A * PG246Weights.scale 50 N 0 (2*b) / D₀ (N : ℝ) := by
  classical
  have hc : IsCompact (𝓡 50) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hM' : ∀ x, |G x| ≤ |M| := by
    intro x
    by_cases hz : G x = 0
    · simp [hz]
    · simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  have hb0 := hb.1
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  have hpoly : ∀ᶠ N : ℕ in atTop, (Real.log (Real.log N))^5 ≤ b * Real.log N := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero
    simp only [one_mul,add_zero] at h
    have he := ((h.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds hb0)).natCast_atTop
    filter_upwards [he,(eventually_gt_atTop (1:ℝ)).natCast_atTop] with n hn hn1
    exact ((div_lt_iff₀ (Real.log_pos hn1)).mp hn).le
  suffices ev : ∀ᶠ N : ℕ in atTop, PG246Weights.massMain 50 N 0 (2*b) 0 G -
      PG246Weights.independentMass 50 N 0 (2*b) 0 G ≤
      (|M|^2 * 3^50 * 20000) * PG246Weights.scale 50 N 0 (2*b) / D₀ N by
    obtain ⟨T,ht'⟩ := eventually_atTop.mp ev
    exact ⟨|M|^2 * 3^50 * 20000,T,fun N hN => ht' N (by exact_mod_cast hN)⟩
  filter_upwards [hlim.eventually_ge_atTop 20000,hpoly,lem_W_size,
    (eventually_gt_atTop (1:ℝ)).natCast_atTop,
    (Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))).natCast_atTop]
    with N hd hpol hw hn hll
  let d := D₀ (N:ℝ)
  let q := ⌊d⌋₊
  let m := W N
  let R := PG246Weights.radius N 0 (2*b)
  let L := Real.log R
  let S := (m.totient:ℝ) / m * L
  let E := 25 / d
  have hd25 : 20000 ≤ d := hd
  have hd0 : 0 < d := by linarith
  have hq : 2 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq' : d ≤ 2*(q:ℝ) := by
    have hlt : d < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hq0 : 0 < (q:ℝ) := by linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from PrimeGaps.W_pos)
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have ht : (1:ℝ) ≤ m.totient := PrimeGaps.one_le_totient_W
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hr : L = b * Real.log N := by
    unfold L R PG246Weights.radius
    rw [Real.log_rpow (lt_trans zero_lt_one hn)]
    ring
  have hL : 0 < L := hr.symm ▸ mul_pos hb0 (Real.log_pos hn)
  have hR : 0 < R := by unfold R PG246Weights.radius; positivity
  have hS : 0 < S := by unfold S; positivity
  have hmS : (m:ℝ)*d ≤ S := by
    have hdll : d ≤ Real.log (Real.log N) :=
      (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hll)).trans (by linarith)
    have h1 : (m:ℝ)^2 * d ≤ L := by
      rw [hr]
      refine le_trans ?_ hpol
      calc
        _ ≤ ((Real.log (Real.log N))^2)^2 * Real.log (Real.log N) :=
          mul_le_mul (pow_le_pow_left₀ hm0.le hw 2) hdll hd0.le (by positivity)
        _ = _ := by ring
    unfold S
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    exact (by ring : (m:ℝ)*d*m = (m:ℝ)^2*d).le.trans (h1.trans (le_mul_of_one_le_left hL.le ht))
  let X := ⌊R⌋₊
  let T := ∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n.totient:ℝ)
  have ht0' : 0 ≤ T := by unfold T; positivity
  have hx : 1 ≤ X := Nat.le_floor (by norm_num; exact (Real.log_pos_iff hR.le).mp hL |>.le)
  have hqbig : 10000 ≤ q := Nat.le_floor (by norm_num; linarith)
  have htB : T ≤ 3*S := by
    let V := (m.totient:ℝ)/m * Real.log X
    have hc : |T - V| ≤ 2 * V / q + 20 * (m:ℝ) :=
      Gaps246.primorial_reciprocal_totient_discrepancy q X hq hx
    have hv : V ≤ S := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < X from hx)) (Nat.floor_le hR.le)) (by positivity)
    have h1 : 2*V/(q:ℝ) ≤ S := by
      rw [div_le_iff₀ hq0]
      have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have h2 : 20 * (m:ℝ) ≤ S := (by nlinarith : 20 * (m:ℝ) ≤ m*d).trans hmS
    linarith [(abs_le.mp hc).2]
  let B := (∏ p ∈ Icc 1 X with p.Prime ∧ p.Coprime m,
      (1+((50:ℕ):ℝ)^2/((p:ℝ)-1)^2))-1
  have he : B ≤ 20000/d := by
    refine (euler X q hqbig).trans ?_
    rw [div_le_div_iff₀ hq0 hd0]
    linarith
  have hmain := Gaps246.finite_cross_majorant (N := N) 0 (2*b) 0 |M| G hM'
  simp only [add_zero,Real.rpow_one] at hmain
  have heq : PG246Weights.scale 50 N 0 (2*b) = (N:ℝ) / m * S^50 := by
    change (m.totient:ℝ)^50 * N * L^50 / (m:ℝ)^(50+1) = _
    unfold S
    rw [mul_pow,div_pow]
    ring
  refine le_trans hmain ?_
  change (N:ℝ)/m * |M|^2 * T^50 * B ≤ _
  rw [heq]
  calc
    _ ≤ (N:ℝ)/m * |M|^2 * T^50 * (20000/d) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (N:ℝ)/m * |M|^2 * (3*S)^50 * (20000/d) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0' htB 50) (by positivity)) (by positivity)
    _ = _ := by change _ = _ / d; ring
