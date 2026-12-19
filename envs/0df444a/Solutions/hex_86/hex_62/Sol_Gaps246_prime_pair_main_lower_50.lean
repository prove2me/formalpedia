-- Prove2me | solution 1 for Gaps246.prime_pair_main_lower_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:14:42.677617+00:00
-- url     : https://prove2.me/submissions/5721415d-4292-4827-bb55-506dfce3b1a1

import Theorems.hex_c8.hex_d1.Thm_Gaps246_prime_grid_error_50
import Theorems.hex_20.hex_b0.Thm_Gaps246_prime_grid_limit_50
import Theorems.hex_7d.hex_7a.Thm_Gaps246_dyadic_prime_count
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
private lemma factorTerm (a x u v : ℝ) (hu : 0 < u) :
    a * (x / v) = x / u * (a * (u / v)) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = a * (x * v⁻¹) * (u⁻¹*u) := by rw [inv_mul_cancel₀ hu.ne', mul_one]
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
private lemma normTerm (u n modulus l b x y : ℝ) (hu : 0 < u) (hn : 0 < n)
    (hw : 0 < modulus) (hl : 0 < l) (hb : 0 < b) :
    (u^50 * n * (b*l)^50 / modulus^(50+1)) *
      (x*l/n*b*(y/(u/modulus*(b*l))^51)) = x/u*y := by
  field_simp <;> ring

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4000 in
theorem solution
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ L B T : ℝ, (θ / 2 - δ) * (∑ m, jEps 50 ε m F) - τ < L ∧
    ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.scale 50 N δ θ * L - B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) ≤
        primeMain 50 N δ θ ε F := by
  classical
  let b := θ/2-δ
  have hb : 0 < b := sub_pos.mpr hd.2
  let J := ∑ m, jEps 50 ε m F
  let X := fun N : ℕ => (Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N
  have hp : Tendsto (fun N : ℕ => X N * Real.log N / N) atTop (𝓝 1) := by
    obtain ⟨C,T,h⟩ := Gaps246.dyadic_prime_count
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hz : Tendsto (fun N : ℕ => C / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [eventually_ge_atTop T,(eventually_gt_atTop (1:ℝ)).natCast_atTop] with N hn hn1
    have hn0 := lt_trans zero_lt_one hn1
    have hlog := Real.log_pos hn1
    rw [Real.dist_eq, show X N * Real.log N / N - 1 =
      (X N - (N:ℝ) / Real.log N) * (Real.log N / N) by field_simp,
      abs_mul,abs_of_pos (div_pos hlog hn0)]
    exact (mul_le_mul_of_nonneg_right (h N hn) (div_pos hlog hn0).le).trans_eq (by field_simp)
  have hc : Tendsto (fun N : ℕ => primeForm 50 N δ θ ε F / gridScale N δ θ ^ 51)
      atTop (𝓝 J) := by
    have hx := (Gaps246.prime_grid_error_50 ε θ he he1 ht hh hr F hf hs δ hd).add
      (Gaps246.prime_grid_limit_50 ε θ he he1 ht hh hr F hf hs δ hd)
    simpa only [sub_div, sub_add_cancel,zero_add] using hx
  let L := b * J - τ / 2
  have hlim : Tendsto (fun N : ℕ => X N * Real.log N / N * b *
      (primeForm 50 N δ θ ε F / gridScale N δ θ ^ 51)) atTop (𝓝 (b*J)) := by
    simpa only [one_mul] using (hp.mul (tendsto_const_nhds (x := b))).mul hc
  have htend : ∀ᶠ N : ℕ in atTop, PG246Weights.scale 50 N δ θ * L ≤ primeMain 50 N δ θ ε F := by
    filter_upwards [hlim.eventually (lt_mem_nhds (show L < b*J by unfold L; linarith)),
      (eventually_gt_atTop (1:ℝ)).natCast_atTop] with N hl hn
    have hn0 := lt_trans zero_lt_one hn
    have hw : (0:ℝ) < W N := Nat.cast_pos.mpr W_pos
    have hu : (0:ℝ) < (W N).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr W_pos)
    have hlog := Real.log_pos hn
    have heq : primeMain 50 N δ θ ε F = X N / (W N).totient * primeForm 50 N δ θ ε F := by
      unfold primeMain primeForm
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      unfold expectedHits pairDensity X
      split
      · exact factorTerm _ _ _ _ hu
      · simp only [mul_zero]
    rw [heq]
    have hs0 : 0 ≤ PG246Weights.scale 50 N δ θ := by unfold PG246Weights.scale; positivity
    refine (mul_le_mul_of_nonneg_left (le_of_lt hl) hs0).trans_eq ?_
    unfold PG246Weights.scale gridScale radius
    rw [Real.log_rpow hn0]
    rw [show θ/2-δ = b from rfl]
    exact normTerm _ _ _ _ _ _ _ hu hn0 hw hlog hb
  obtain ⟨T,hT⟩ := eventually_atTop.mp htend
  refine ⟨L,0,T,?_,fun N hN => ?_⟩
  · change b*J-τ < L
    unfold L
    linarith
  · simpa only [zero_mul,zero_div,sub_zero] using hT N (by exact_mod_cast hN)
