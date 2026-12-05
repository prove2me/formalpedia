-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T03:28:35.73236+00:00
-- url     : https://prove2.me/submissions/2dc2e99f-3855-45d2-989d-dba8121b08e3

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Mathlib

set_option linter.all false
set_option linter.deprecated false

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 2: shared notation

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Chapter 2
(printed pages 57, 59, 66; one-based PDF pages 67, 69, 76).

* (2.1.1)  `R(q) := q^{1/5}/(1 + q/(1 + q^2/(1 + q^3/(1 + ⋯))))`, `|q| < 1`.
* (2.1.2)  `S(q) := -R(-q)`.
* (2.2.2)  `f(-q) := (q;q)_∞`, where `(a;q)_∞ = ∏_{n ≥ 0} (1 - a q^n)`.
* (2.3.1)  `φ(q) := (-q;-q)_∞ / (q;-q)_∞`.
* (2.3.2)  `ψ(q) := (q^2;q^2)_∞ / (q;q^2)_∞`.
* (2.3.3)  `χ(-q) := (q;q^2)_∞`.

Every entry of the chapter that uses these functions is evaluated at a real
argument `0 < q < 1`, where all fractional powers are the positive real ones.
Accordingly everything here is real-valued.

The continued fraction is formalised through its finite approximants, read
from the last denominator backwards (the same device as
`RNotes.PartI.Chapter07.Entry_7_3_1`).  For `S(q) = -R(-q)` with `q > 0` the
real fifth root `(-q)^{1/5} = -q^{1/5}` is used, so
`S(q) = q^{1/5}/(1 - q/(1 + q^2/(1 - q^3/(1 + ⋯))))`, which is positive, as
the book uses it ("because `S(q) > 0`", proof of Entry 2.2.2).
-/

namespace RNotes.PartI.Chapter02

open Filter

/-- `cfTail x n k = 1 + x^(k+1)/(1 + x^(k+2)/(⋯/(1 + x^(k+n)/1)))`, the depth-`n`
tail of the Rogers--Ramanujan continued fraction beginning after the `k`-th
partial numerator. -/
noncomputable def cfTail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + x ^ (k + 1) / cfTail x n (k + 1)



/-- The `n`-th approximant of `S(q) = -R(-q)`, (2.1.2), for `q > 0`
(real fifth root of `-q`). -/
noncomputable def srApprox (q : ℝ) (n : ℕ) : ℝ :=
  q ^ ((1 : ℝ) / 5) / cfTail (-q) n 0



/-- `S(q) = -R(-q)`, (2.1.2), as the limit of its approximants. -/
noncomputable def S (q : ℝ) : ℝ :=
  limUnder atTop (srApprox q)

/-- The real infinite product `(a;q)_∞ = ∏_{n ≥ 0} (1 - a q^n)`. -/
noncomputable def qPochR (a q : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - a * q ^ n)









/-- If the approximants of `S(q)` converge to `v`, then `S(q) = v`. -/
theorem S_eq_of_tendsto {q v : ℝ} (h : Tendsto (srApprox q) atTop (nhds v)) : S q = v :=
  h.limUnder_eq







end RNotes.PartI.Chapter02

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Real convergence of the Rogers--Ramanujan approximants (Q16894)

For |x| < 1 every literal backward tail is bounded below by
1 - |x|. The alternating-sign case uses an additional invariant:
if the first numerator is nonnegative, the whole tail is at least 1.

We compare arbitrary finite extensions using a finite product error
majorant, then use the ratio test and real completeness. This proves
convergence of the actual rrApprox and srApprox in Chapter02.Basic,
with positive limits and explicit quantitative bounds.

Key results:
1. gap: the uniform bound 1 - |x|
2. cfTail_bounds: uniform lower/upper bounds and sign-sensitive bound
3. cfTail_pos, cfTail_ne_zero: positivity and nonvanishing
4. tailError: explicit error majorant for arbitrary extensions
5. cfTail_extension_error: error bound for finite extensions
6. tailError_summable, tailError_tendsto_zero: ratio-test proof
7. cfTail_cauchy, cfTail_exists_limit: Cauchy sequence and limit existence
8. rrApprox_bounds, srApprox_bounds: bounds for scaled reciprocals
9. rrApprox_quantitative, srApprox_quantitative: convergence with error bounds
10. rrApprox_tendsto_pos, srApprox_tendsto_pos: convergence to positive limits
11. rrApprox_tendsto_R, srApprox_tendsto_S: identification with existing definitions
-/

namespace RNotes.PartI.Chapter02.RRRealConvergence

open Filter Topology
open scoped BigOperators
open RNotes.PartI.Chapter02

noncomputable def gap (x : ℝ) : ℝ := 1 - |x|

lemma gap_pos (x : ℝ) (hx : |x| < 1) : 0 < gap x := by
  exact sub_pos.mpr hx

lemma gap_le_one (x : ℝ) : gap x ≤ 1 := by
  unfold gap
  linarith only [abs_nonneg x]

lemma one_le_inv_gap (x : ℝ) (hx : |x| < 1) :
    (1 : ℝ) ≤ 1 / gap x := by
  apply (le_div_iff₀ (gap_pos x hx)).2
  simpa only [one_mul] using gap_le_one x

private lemma abs_power_le_abs (x : ℝ) (hx : |x| < 1)
    (k : ℕ) : |x ^ (k+1)| ≤ |x| := by
  rw [abs_pow, pow_succ]
  calc
    |x| ^ k * |x| ≤ 1 * |x| :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg x) hx.le) (abs_nonneg x)
    _ = |x| := one_mul _

/-- Uniform lower/upper bounds and the sign-sensitive auxiliary bound. -/
theorem cfTail_bounds (x : ℝ) (hx : |x| < 1) :
    ∀ n k : ℕ,
      gap x ≤ cfTail x n k ∧
      cfTail x n k ≤ 1 / gap x ∧
      (0 ≤ x^(k+1) → 1 ≤ cfTail x n k) := by
  have hd : 0 < gap x := gap_pos x hx
  have hd1 : gap x ≤ 1 := gap_le_one x
  have hu1 : (1 : ℝ) ≤ 1 / gap x := one_le_inv_gap x hx
  intro n
  induction n with
  | zero =>
      intro k
      change gap x ≤ 1 ∧
        (1 : ℝ) ≤ 1/gap x ∧ (0 ≤ x^(k+1) → (1:ℝ) ≤ 1)
      exact ⟨hd1, hu1, fun _ => le_rfl⟩
  | succ n ih =>
      intro k
      let u := cfTail x n (k+1)
      have hu : gap x ≤ u := (ih (k+1)).1
      have hup : 0 < u := lt_of_lt_of_le hd hu
      have hpw := abs_power_le_abs x hx k
      have hupper : x^(k+1)/u ≤ |x|/gap x := by
        calc
          x^(k+1)/u ≤ |x^(k+1)|/u :=
            div_le_div_of_nonneg_right (le_abs_self _) hup.le
          _ ≤ |x|/u :=
            div_le_div_of_nonneg_right hpw hup.le
          _ ≤ |x|/gap x :=
            div_le_div_of_nonneg_left (abs_nonneg x) hd hu
      have huEq : 1 + |x|/gap x = 1/gap x := by
        have hsum : gap x + |x| = 1 := by unfold gap; ring
        calc
          _ = (gap x + |x|)/gap x := by
            field_simp [ne_of_gt hd] <;> ring
          _ = _ := by rw [hsum]
      have hlow : -|x| ≤ x^(k+1)/u := by
        by_cases hsign : 0 ≤ x^(k+1)
        · exact le_trans (neg_nonpos.mpr (abs_nonneg x))
            (div_nonneg hsign hup.le)
        · have hxneg : x < 0 := by
            by_contra! hn
            exact hsign (pow_nonneg hn _)
          have hnext : 0 ≤ x^(k+2) := by
            rw [show k+2 = (k+1)+1 by omega, pow_succ]
            exact mul_nonneg_of_nonpos_of_nonpos
              (le_of_not_ge hsign) hxneg.le
          have huone : 1 ≤ u := (ih (k+1)).2.2 hnext
          have hm : -|x| * u ≤ -|x| := by
            simpa only [mul_one] using
              mul_le_mul_of_nonpos_left huone
                (neg_nonpos.mpr (abs_nonneg x))
          apply (le_div_iff₀ hup).2
          exact hm.trans ((neg_le_neg hpw).trans (neg_abs_le _))
      change gap x ≤ 1 + x^(k+1)/u ∧
        1+x^(k+1)/u ≤ 1/gap x ∧
        (0 ≤ x^(k+1) → 1 ≤ 1+x^(k+1)/u)
      refine ⟨?_, ?_, ?_⟩
      · unfold gap
        linarith only [hlow]
      · calc
          1+x^(k+1)/u ≤ 1+|x|/gap x :=
            by linarith only [hupper]
          _ = _ := huEq
      · intro hsign
        have hn := div_nonneg hsign hup.le
        linarith only [hn]

theorem cfTail_pos (x : ℝ) (hx : |x| < 1) (n k : ℕ) :
    0 < cfTail x n k :=
  lt_of_lt_of_le (gap_pos x hx) (cfTail_bounds x hx n k).1



/-- Uniform reciprocal-difference estimate on the positive half-line. -/
private lemma div_sub_div_abs_le (a u v d : ℝ)
    (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    |a/u-a/v| ≤ (|a|/d^2)*|u-v| := by
  have hu0 : 0 < u := lt_of_lt_of_le hd hu
  have hv0 : 0 < v := lt_of_lt_of_le hd hv
  have hp : d^2 ≤ u*v := by
    simpa only [pow_two] using mul_le_mul hu hv hd.le hu0.le
  have he : a/u-a/v = a*(v-u)/(u*v) := by
    field_simp [ne_of_gt hu0, ne_of_gt hv0] <;> ring
  rw [he]
  simp only [abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hv0,
    abs_sub_comm v u]
  calc
    |a| * |u-v| / (u*v) ≤ |a| * |u-v| / d^2 :=
      div_le_div_of_nonneg_left
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (pow_pos hd _) hp
    _ = (|a|/d^2)*|u-v| := by ring

/-- Lipschitz factor of the kth backward step. -/
noncomputable def tailFactor (x : ℝ) (k : ℕ) : ℝ :=
  |x|^(k+1) / (gap x)^2

lemma tailFactor_nonneg (x : ℝ) (k : ℕ) : 0 ≤ tailFactor x k := by
  unfold tailFactor
  positivity

lemma cfTail_step_diff_le (x : ℝ) (hx : |x| < 1)
    (n m k : ℕ) :
    |cfTail x (n+1) k - cfTail x (m+1) k| ≤
      tailFactor x k *
        |cfTail x n (k+1) - cfTail x m (k+1)| := by
  let a := x^(k+1)
  let u := cfTail x n (k+1)
  let v := cfTail x m (k+1)
  change |(1+a/u)-(1+a/v)| ≤ tailFactor x k * |u-v|
  rw [show (1+a/u)-(1+a/v) = a/u-a/v by ring]
  have h := div_sub_div_abs_le a u v (gap x) (gap_pos x hx)
    (cfTail_bounds x hx n (k+1)).1
    (cfTail_bounds x hx m (k+1)).1
  simpa only [a, abs_pow, tailFactor] using h

/-- An explicit error majorant for arbitrary extensions of a depth-n tail. -/
noncomputable def tailError (x : ℝ) (k n : ℕ) : ℝ :=
  (2/gap x) * ∏ i ∈ Finset.range n, tailFactor x (k+i)

lemma tailError_nonneg (x : ℝ) (hx : |x| < 1) (k n : ℕ) :
    0 ≤ tailError x k n := by
  unfold tailError
  exact mul_nonneg (div_nonneg (by norm_num) (gap_pos x hx).le)
    (Finset.prod_nonneg (fun i _ => tailFactor_nonneg x (k+i)))

@[simp] lemma tailError_zero (x : ℝ) (k : ℕ) :
    tailError x k 0 = 2/gap x := by
  simp [tailError]

lemma tailError_front (x : ℝ) (k n : ℕ) :
    tailError x k (n+1) =
      tailFactor x k * tailError x (k+1) n := by
  unfold tailError
  rw [Finset.prod_range_succ']
  have he :
      (fun i : ℕ => tailFactor x (k+(i+1))) =
        (fun i : ℕ => tailFactor x (k+1+i)) := by
    funext i
    rw [show k+(i+1) = k+1+i by omega]
  rw [he]
  simp only [Nat.add_zero]
  ring

lemma tailError_succ (x : ℝ) (k n : ℕ) :
    tailError x k (n+1) =
      tailError x k n * tailFactor x (k+n) := by
  unfold tailError
  rw [Finset.prod_range_succ]
  ring

/-- Comparing a finite tail to any longer finite tail, uniformly in the
extension length. -/
theorem cfTail_extension_error (x : ℝ) (hx : |x| < 1) :
    ∀ n m k : ℕ,
      |cfTail x (n+m) k - cfTail x n k| ≤ tailError x k n := by
  intro n
  induction n with
  | zero =>
      intro m k
      simp only [Nat.zero_add, cfTail, tailError_zero]
      have hu := (cfTail_bounds x hx m k).2.1
      have hp := (cfTail_pos x hx m k).le
      have hi := one_le_inv_gap x hx
      rw [show (2:ℝ)/gap x = 2*(1/gap x) by ring]
      apply abs_le.mpr
      constructor <;> linarith only [hu, hp, hi]
  | succ n ih =>
      intro m k
      rw [show n+1+m = (n+m)+1 by omega]
      calc
        _ ≤ tailFactor x k *
              |cfTail x (n+m) (k+1) - cfTail x n (k+1)| :=
          cfTail_step_diff_le x hx (n+m) n k
        _ ≤ tailFactor x k * tailError x (k+1) n :=
          mul_le_mul_of_nonneg_left (ih m (k+1))
            (tailFactor_nonneg x k)
        _ = tailError x k (n+1) := (tailError_front x k n).symm

/-- The factors of the error majorant tend to zero. -/
lemma tailFactor_tendsto_zero (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => tailFactor x (k+n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => k+n+1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hp : Tendsto (fun n : ℕ => |x|^(k+n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).comp hs
  simpa only [tailFactor, zero_div] using hp.div_const ((gap x)^2)

/-- Ratio-test proof: the nonnegative error majorant is summable,
and hence tends to zero. -/
theorem tailError_summable (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Summable (tailError x k) := by
  have hf : ∀ᶠ n : ℕ in atTop, tailFactor x (k+n) ≤ (1/2 : ℝ) :=
    (tailFactor_tendsto_zero x hx k).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))
  apply summable_of_ratio_norm_eventually_le
    (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [hf] with n hn
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (tailError_nonneg x hx k (n+1)),
    abs_of_nonneg (tailError_nonneg x hx k n)]
  rw [tailError_succ]
  calc
    tailError x k n * tailFactor x (k+n) ≤
        tailError x k n * (1/2) :=
      mul_le_mul_of_nonneg_left hn (tailError_nonneg x hx k n)
    _ = _ := by ring

theorem tailError_tendsto_zero (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Tendsto (tailError x k) atTop (𝓝 0) :=
  (tailError_summable x hx k).tendsto_atTop_zero

theorem cfTail_cauchy (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    CauchySeq (fun n : ℕ => cfTail x n k) := by
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop, tailError x k n < ε :=
    (tailError_tendsto_zero x hx k).eventually
      (eventually_lt_nhds hε)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro n hn
  have hh := cfTail_extension_error x hx N (n-N) k
  rw [show N+(n-N) = n by omega] at hh
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hh (hN N le_rfl)

/-- Actual convergence of the literal tails, with closed interval bounds
and an explicit error bound for every depth. -/
theorem cfTail_exists_limit (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    ∃ t : ℝ,
      Tendsto (fun n : ℕ => cfTail x n k) atTop (𝓝 t) ∧
      gap x ≤ t ∧ t ≤ 1/gap x ∧
      ∀ n : ℕ, |t-cfTail x n k| ≤ tailError x k n := by
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cfTail_cauchy x hx k)
  have hlo : gap x ≤ t := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall (fun n => (cfTail_bounds x hx n k).1))
  have hup : t ≤ 1/gap x := by
    exact le_of_tendsto ht
      (Eventually.of_forall (fun n => (cfTail_bounds x hx n k).2.1))
  refine ⟨t, ht, hlo, hup, ?_⟩
  intro n
  have hs : Tendsto (fun m : ℕ => n+m) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b, fun m hm => by omega⟩
  have hd : Tendsto (fun m : ℕ => cfTail x (n+m) k - cfTail x n k)
      atTop (𝓝 (t-cfTail x n k)) :=
    (ht.comp hs).sub tendsto_const_nhds
  have ha : Tendsto (fun m : ℕ => |cfTail x (n+m) k-cfTail x n k|)
      atTop (𝓝 |t-cfTail x n k|) := hd.abs
  exact le_of_tendsto ha
    (Eventually.of_forall (fun m => cfTail_extension_error x hx n m k))

/-- Bounds for the scaled reciprocal of a number in [d,1/d]. -/
private lemma scaled_bounds (a d t : ℝ)
    (ha : 0 < a) (hd : 0 < d)
    (hl : d ≤ t) (hu : t ≤ 1/d) :
    a*d ≤ a/t ∧ a/t ≤ a/d := by
  have ht : 0 < t := lt_of_lt_of_le hd hl
  have hdt : d*t ≤ 1 := by
    have hh := (le_div_iff₀ hd).1 hu
    simpa only [mul_comm] using hh
  constructor
  · apply (le_div_iff₀ ht).2
    calc
      (a*d)*t = a*(d*t) := by ring
      _ ≤ a*1 := mul_le_mul_of_nonneg_left hdt ha.le
      _ = a := mul_one _
  · exact div_le_div_of_nonneg_left ha.le hd hl



theorem scaled_cfTail_limit (x a : ℝ) (hx : |x| < 1) (ha : 0 < a) :
    ∃ r : ℝ,
      Tendsto (fun n : ℕ => a/cfTail x n 0) atTop (𝓝 r) ∧
      a*gap x ≤ r ∧ r ≤ a/gap x ∧
      ∀ n : ℕ, |a/cfTail x n 0-r| ≤
        (a/(gap x)^2)*tailError x 0 n := by
  obtain ⟨t,ht,hlo,hup,herr⟩ := cfTail_exists_limit x hx 0
  have hd : 0 < gap x := gap_pos x hx
  have ht0 : 0 < t := lt_of_lt_of_le hd hlo
  have hlim : Tendsto (fun n : ℕ => a/cfTail x n 0)
      atTop (𝓝 (a/t)) :=
    (tendsto_const_nhds (x := a)).div ht (ne_of_gt ht0)
  obtain ⟨hrl,hru⟩ := scaled_bounds a (gap x) t ha hd hlo hup
  refine ⟨a/t,hlim,hrl,hru,?_⟩
  intro n
  have h := div_sub_div_abs_le a (cfTail x n 0) t (gap x) hd
    (cfTail_bounds x hx n 0).1 hlo
  rw [abs_of_pos ha] at h
  have hn : |cfTail x n 0-t| ≤ tailError x 0 n := by
    rw [abs_sub_comm]
    exact herr n
  exact h.trans (mul_le_mul_of_nonneg_left hn
    (div_nonneg ha.le (sq_nonneg _)))

/-! ## Literal Chapter 2 approximants -/







theorem srApprox_quantitative (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ s : ℝ, Tendsto (srApprox q) atTop (𝓝 s) ∧
      q^((1:ℝ)/5)*(1-q) ≤ s ∧ s ≤ q^((1:ℝ)/5)/(1-q) ∧
      ∀ n : ℕ, |srApprox q n-s| ≤
        (q^((1:ℝ)/5)/(1-q)^2)*tailError (-q) 0 n := by
  have hx : |(-q:ℝ)| < 1 := by
    simpa only [abs_neg, abs_of_pos hq] using hq1
  first | exact scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)
        | (have hsimpa_aux := scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [srApprox, gap, abs_neg, abs_of_pos hq] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [srApprox, gap, abs_neg, abs_of_pos hq] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa only [srApprox, gap, abs_neg, abs_of_pos hq] using scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)



/-- Core theorem: actual negative-nome RR convergence to a strictly
positive limit, with the real positive fifth-root normalization of S. -/
theorem srApprox_tendsto_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ s : ℝ, Tendsto (srApprox q) atTop (𝓝 s) ∧ 0 < s := by
  obtain ⟨s,hs,hl,_,_⟩ := srApprox_quantitative q hq hq1
  exact ⟨s,hs,lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos hq _) (sub_pos.mpr hq1)) hl⟩



/-- Identify the actual limit with the existing limUnder definition S. -/
theorem srApprox_tendsto_S (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (srApprox q) atTop (𝓝 (S q)) ∧ 0 < S q := by
  obtain ⟨s,hs,hp⟩ := srApprox_tendsto_pos q hq hq1
  rw [S_eq_of_tendsto hs]
  exact ⟨hs,hp⟩

end RNotes.PartI.Chapter02.RRRealConvergence

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-Pochhammer interface

The raw value is Lean-total, as are Mathlib's `tprod` and division. Source
theorems must carry the `HasProd`, nonzero, and summability facts that give
these values their intended analytic meaning.
-/

namespace RNotes

/-- The factors in `(a;q)_∞`. -/
def qPochhammerFactor (a q : ℂ) (n : ℕ) : ℂ :=
  1 - a * q ^ n

/-- Raw infinite q-Pochhammer value. This definition alone asserts no convergence. -/
noncomputable def qPochhammerInfinity (a q : ℂ) : ℂ :=
  ∏' n : ℕ, qPochhammerFactor a q n



/-- The raw `tprod` has the intended meaning at these parameters. -/
def QPochhammerConverges (a q : ℂ) : Prop :=
  HasProd (qPochhammerFactor a q) (qPochhammerInfinity a q)

/-- The product `(a;q)_∞` converges for every `a` when `‖q‖ < 1`. -/
theorem qPochhammer_converges (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammerConverges a q := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hprod : Multipliable (fun n : ℕ => (1 : ℂ) + -(a * q ^ n)) :=
    multipliable_one_add_of_summable hnorm
  have hfac : qPochhammerFactor a q = fun n : ℕ => (1 : ℂ) + -(a * q ^ n) := by
    funext n
    simp [qPochhammerFactor, sub_eq_add_neg]
  unfold QPochhammerConverges qPochhammerInfinity
  rw [hfac]
  exact hprod.hasProd

/-- A convergent q-Pochhammer product is nonzero when none of its factors vanish. -/
theorem qPochhammerInfinity_ne_zero (a q : ℂ) (hq : ‖q‖ < 1)
    (hf : ∀ n : ℕ, qPochhammerFactor a q n ≠ 0) :
    qPochhammerInfinity a q ≠ 0 := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hfactor : ∀ n : ℕ, (1 : ℂ) + -(a * q ^ n) ≠ 0 := by
    intro n
    simpa [qPochhammerFactor, sub_eq_add_neg] using hf n
  simpa [qPochhammerInfinity, qPochhammerFactor, sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(a * q ^ n))
      hfactor hnorm)

/-! ## Elementary product algebra -/









end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Basic objects for q-series formalization

Definitions used throughout *An Invitation to q-Series* (Hei-Chi Chan, 2011):
partitions, triangular and pentagonal numbers, the q-Pochhammer symbol,
finite sums, and Gaussian (q-binomial) coefficients.

These live in the root `RNotesQseries` namespace so individual
chapters (in `RNotesQseries.PartI.Ch02` etc.) can reuse them
without prefix juggling.
-/

namespace RNotesQseries

/-! ### Partitions (Ch 1) -/











/-! ### Triangular and pentagonal numbers (Ch 1, Ch 4) -/

/-- Triangular number `n (n + 1) / 2`. -/
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp] theorem triangular_one : triangular 1 = 1 := by
  simp [triangular]





















/-! ### q-Pochhammer (Ch 1) -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

/-- General q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]













end CommRing

/-! ### Finite sums (Ch 3) -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A simple finite summation helper: `natSum f n = f 0 + … + f n`. -/
def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl











/-! ### Gaussian (q-binomial) coefficients (Ch 3) -/

/-- Gaussian (q-binomial) coefficients, defined recursively as in Chapter 3. -/
def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem gaussianBinom_zero_left_succ (q : R) (k : Nat) :
    gaussianBinom q 0 (Nat.succ k) = 0 := rfl

end CommSemiring

end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Thin facade over the pinned public q-series dependency

Only declarations whose statements and axiom closures have been audited should
be re-exported here. Adding an alias is therefore a review action, not a
convenience import.
-/

namespace RNotes.Upstream

abbrev finiteQPochhammer {R : Type*} [CommRing R] (q : R) : ℕ → R :=
  RNotesQseries.qPochhammer q

abbrev finiteQPoch {R : Type*} [CommRing R] (a q : R) : ℕ → R :=
  RNotesQseries.qPoch a q







end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 3: shared notation (complex q-series side)

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Section 3.1,
printed pages 85--86 (one-based PDF pages 95--96).  Read from the rendered pages.

* (3.1.1) `R(q) := q^{1/5}/(1 + q/(1 + q^2/(1 + q^3/(1 + ⋯))))`, `|q| < 1`.
* (3.1.2) `F(q) := q^{-1/5} R(q)` and `C(q) := 1/F(q)`.
  Thus `F(q) = 1/(1 + q/(1 + q^2/(1 + ⋯)))` involves no fractional power, and is
  formalised here over `ℂ` through its finite approximants, read from the last
  denominator backwards (the device of `RNotes.PartI.Chapter02.Basic`, but complex).
* (3.1.3) `G(q) := ∑ q^{n^2}/(q;q)_n`, `H(q) := ∑ q^{n(n+1)}/(q;q)_n`.
* (3.1.4) `G₁(q) := ∑ q^{n^2}/(q^4;q^4)_n`, `H₁(q) := ∑ q^{n(n+2)}/(q^4;q^4)_n`.
* `(a;q)_n := ∏_{k=0}^{n-1} (1 - a q^k)`, `(a;q)_∞ := lim (a;q)_n`.
* (3.1.5) `f(-q) := (q;q)_∞`.

The real-variable entries of the chapter (those with radicals and fractional
powers, Entries 3.2.7--3.2.15) use the real `R` of `RNotes.PartI.Chapter02.Basic`,
whose definition (2.1.1) is literally the same as (3.1.1).
-/

namespace RNotes.PartI.Chapter03

open Filter

/-- `cfTail x n k = 1 + x^(k+1)/(1 + x^(k+2)/(⋯/(1 + x^(k+n)/1)))`. -/
noncomputable def cfTail (x : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n + 1, k => 1 + x ^ (k + 1) / cfTail x n (k + 1)

/-- The `n`-th approximant `1/(1 + q/(1 + ⋯ + q^n))` of `F(q) = q^{-1/5} R(q)`. -/
noncomputable def Fapprox (q : ℂ) (n : ℕ) : ℂ :=
  1 / cfTail q n 0





/-- Rogers--Ramanujan function `G(q) = ∑ q^{n^2}/(q;q)_n`, (3.1.3). -/
noncomputable def G (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * n) / RNotes.Upstream.finiteQPochhammer q n

/-- Rogers--Ramanujan function `H(q) = ∑ q^{n(n+1)}/(q;q)_n`, (3.1.3). -/
noncomputable def H (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) / RNotes.Upstream.finiteQPochhammer q n





/-- `(a;q)_∞`. -/
noncomputable abbrev poch (a q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity a q













end RNotes.PartI.Chapter03

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 2 — Part I: First proof of Jacobi's triple product (functional equation)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 2, pp. 5–10.)

Chapter 2 proves Jacobi's triple product identity by exhibiting a function
that satisfies a functional equation `F(qz) = (1 + z) F(z)` and pinning it
down via growth/uniqueness arguments.

Truncated forms of the product and bilateral series are defined here as
recursive `def`s; the infinite forms `jacobiInfiniteProduct` and
`jacobiInfiniteSeries` use Mathlib's `tprod` and `tsum`. The final identity
`jacobiTripleProduct` is proved in `Chapter03.lean`, where the finite-JTP
machinery needed for the Gaussian-tail argument is available.
-/

namespace RNotesQseries
namespace PartI
namespace Ch02

section Field

variable {R : Type*} [Field R]



















end Field

section InfiniteForms

open Filter
open scoped Topology

/--
The infinite Jacobi triple product side
`∏_{n=1}^∞ (1 - q^{2n})(1 + z q^{2n-1})(1 + z⁻¹ q^{2n-1})`.
Returns 1 if the family is not multipliable, following Mathlib's `tprod`
convention.
-/
noncomputable def jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  ∏' n : ℕ+, (1 - q ^ (2 * n.val)) *
    (1 + z * q ^ (2 * n.val - 1)) *
    (1 + z⁻¹ * q ^ (2 * n.val - 1))

/-- The even product factor, Nat-indexed from exponent `2`. -/
def jacobiProductEvenFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (2 * (n + 1))

/-- One odd product factor family, Nat-indexed from exponent `1`. -/
def jacobiProductOddFactor (q c : ℂ) (n : ℕ) : ℂ :=
  1 + c * q ^ (2 * (n + 1) - 1)

/-- The full Nat-indexed product factor for Chapter 2's JTP product side. -/
noncomputable def jacobiProductNatFactor (q z : ℂ) (n : ℕ) : ℂ :=
  jacobiProductEvenFactor q n * jacobiProductOddFactor q z n *
    jacobiProductOddFactor q z⁻¹ n

/-- The zero-based finite product corresponding to the infinite JTP product side. -/
noncomputable def jacobiProductPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, jacobiProductNatFactor q z n

/-- N=0 sanity for `jacobiProductPartial`. -/
@[simp] theorem jacobiProductPartial_zero (q z : ℂ) :
    jacobiProductPartial q z 0 = 1 := by
  simp [jacobiProductPartial]



/-- The zero-based finite product is the expected product of three q-Pochhammer factors. -/
theorem jacobiProductPartial_eq_qPoch (q z : ℂ) (N : ℕ) :
    jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * qPoch (-(z * q)) (q ^ 2) N *
        qPoch (-(z⁻¹ * q)) (q ^ 2) N := by
  induction N with
  | zero =>
      simp [jacobiProductPartial]
  | succ N ih =>
      rw [jacobiProductPartial, Finset.prod_range_succ]
      change jacobiProductPartial q z N * jacobiProductNatFactor q z N =
        qPoch (q ^ 2) (q ^ 2) (N + 1) * qPoch (-(z * q)) (q ^ 2) (N + 1) *
          qPoch (-(z⁻¹ * q)) (q ^ 2) (N + 1)
      rw [ih]
      have heven : q ^ 2 * (q ^ 2) ^ N = q ^ (2 * (N + 1)) := by
        rw [show q ^ 2 * (q ^ 2) ^ N = (q ^ 2) ^ (N + 1) by
          rw [pow_succ]
          ring]
        rw [pow_mul]
      have hodd : z * q * (q ^ 2) ^ N = z * q ^ (2 * (N + 1) - 1) := by
        rw [show z * q * (q ^ 2) ^ N = z * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      have hoddInv : z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * q ^ (2 * (N + 1) - 1) := by
        rw [show z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor,
        heven, hodd, hoddInv]
      ring

/-- The product-side definition can be read as a Nat-indexed product starting at `n = 0`. -/
theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z = ∏' n : ℕ, jacobiProductNatFactor q z n := by
  rw [jacobiInfiniteProduct]
  rw [tprod_pnat_eq_tprod_succ (f := fun m : ℕ => (1 - q ^ (2 * m)) *
    (1 + z * q ^ (2 * m - 1)) * (1 + z⁻¹ * q ^ (2 * m - 1)))]
  simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor]

/-- The bilateral series `∑_{n = -∞}^{∞} z^n q^{n^2}`. -/
noncomputable def jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ n * q ^ (n ^ 2)

/-- The symmetric finite partial sum of the bilateral JTP series. -/
noncomputable def jacobiSeriesSymmetricPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ^ n * q ^ (n ^ 2)

/-- The pair of symmetric nonzero terms added at height `n + 1`. -/
noncomputable def jacobiSeriesSymmetricPairTerm (q z : ℂ) (n : ℕ) : ℂ :=
  z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) +
    z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)

/-- The sum of the norms of the two summands in a symmetric nonzero pair. -/
noncomputable def jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (n : ℕ) : ℝ :=
  ‖z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2)‖ +
    ‖z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)‖

/-- The sum of the first `N` symmetric nonzero term pairs. -/
noncomputable def jacobiSeriesSymmetricPairPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, jacobiSeriesSymmetricPairTerm q z n

@[simp] theorem jacobiSeriesSymmetricPairPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPairPartial q z 0 = 0 := by
  simp [jacobiSeriesSymmetricPairPartial]





@[simp] theorem jacobiSeriesSymmetricPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPartial q z 0 = 1 := by
  simp [jacobiSeriesSymmetricPartial]

/-- Symmetric partial sums grow by adding the next negative and positive exponent terms. -/
theorem jacobiSeriesSymmetricPartial_succ (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z (N + 1) =
      jacobiSeriesSymmetricPartial q z N + jacobiSeriesSymmetricPairTerm q z N := by
  simp only [jacobiSeriesSymmetricPartial, jacobiSeriesSymmetricPairTerm]
  norm_num only [Int.natCast_add, Int.natCast_one]
  rw [Finset.Icc_succ_succ N N]
  have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (N : ℤ))
      ({-((N : ℤ) + 1), (N : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp [Finset.mem_Icc] at ha hb
    rcases hb with hb | hb <;> omega
  rw [Finset.sum_union hdisj]
  rw [Finset.sum_pair (by omega)]

/-- A symmetric partial sum is the zero term plus the first `N` nonzero symmetric pairs. -/
theorem jacobiSeriesSymmetricPartial_eq_one_add_pairPartial (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z N =
      1 + jacobiSeriesSymmetricPairPartial q z N := by
  induction N with
  | zero =>
      simp [jacobiSeriesSymmetricPairPartial]
  | succ N ih =>
      rw [jacobiSeriesSymmetricPartial_succ, ih]
      simp [jacobiSeriesSymmetricPairPartial, Finset.sum_range_succ]
      ring



/--
The one-sided Jacobi series is summable for `‖q‖ < 1`.
The proof uses the quadratic exponent to dominate the terms by a geometric
series: eventually `‖z‖ * ‖q‖^n ≤ 1/2`.
-/
theorem summable_jacobiSeries_nat (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => z ^ n * q ^ (n * n) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ((1 / 2 : ℝ) ^ n))
    ?hgeom ?hbound
  · exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  · have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    have hscale : Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hqpow :
        Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 (‖z‖ * 0)))
    have hev_atTop : ∀ᶠ n : ℕ in atTop, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
      hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hev : ∀ᶠ n : ℕ in cofinite, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) := by
      rw [Filter.eventually_cofinite]
      rcases Filter.eventually_atTop.mp hev_atTop with ⟨N, hN⟩
      refine (Set.finite_lt_nat N).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn ⊢
      by_contra hlt
      exact hn (hN n (le_of_not_gt hlt))
    filter_upwards [hev] with n hn
    have hbase_nonneg : 0 ≤ ‖z‖ * ‖q‖ ^ n :=
      mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg q) n)
    have hnorm : ‖z ^ n * q ^ (n * n)‖ = (‖z‖ * ‖q‖ ^ n) ^ n := by
      rw [norm_mul, norm_pow, norm_pow, pow_mul, mul_pow]
    rw [hnorm]
    exact pow_le_pow_left₀ hbase_nonneg hn n

/-- The bilateral Jacobi series defining `jacobiInfiniteSeries` is summable for `‖q‖ < 1`. -/
theorem summable_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ => z ^ n * q ^ (n ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_jacobiSeries_nat q z hq).congr fun n => by
      have hsq : ((n : ℤ) ^ 2) = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [zpow_natCast, hsq, zpow_natCast]
  · exact (summable_jacobiSeries_nat q z⁻¹ hq).congr fun n => by
      have hsq : (-(n : ℤ)) ^ 2 = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [hsq, zpow_natCast]
      simp [zpow_neg, zpow_natCast, inv_pow]

/-- A constant multiple of a geometric sequence has summable norms. -/
theorem summable_norm_mul_geometric_complex (c r : ℂ) (hr : ‖r‖ < 1) :
    Summable fun n : ℕ => ‖c * r ^ n‖ := by
  exact summable_norm_iff.mpr ((summable_geometric_of_norm_lt_one hr).mul_left c)

private theorem summable_norm_jacobiProduct_first_tail (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖-q ^ (2 * (k + 1))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (-(q ^ 2)) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  rw [show -q ^ 2 * (q ^ 2) ^ k = -((q ^ 2) ^ (k + 1)) by
    rw [pow_succ]
    ring]
  rw [pow_mul]

private theorem summable_norm_jacobiProduct_odd_tail (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖c * q ^ (2 * (k + 1) - 1)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (c * q) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp]
  rw [show c * q * (q ^ 2) ^ k = c * q ^ (2 * k + 1) by
    have hqpow : q * (q ^ 2) ^ k = q ^ (2 * k + 1) := by
      rw [← pow_mul]
      rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add]
      simp
    rw [show c * q * (q ^ 2) ^ k = c * (q * (q ^ 2) ^ k) by ring, hqpow]]

/-- The even `ℕ`-indexed product component is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductEvenFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductEvenFactor q n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_first_tail q hq)
  simpa [jacobiProductEvenFactor, sub_eq_add_neg] using h

/-- No even product factor vanishes when `‖q‖ < 1`. -/
theorem jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    jacobiProductEvenFactor q n ≠ 0 := by
  intro hzero
  have hqpow_lt : ‖q ^ (2 * (n + 1))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h_eq : q ^ (2 * (n + 1)) = 1 := by
    have hzero' : 1 - q ^ (2 * (n + 1)) = 0 := by
      simpa [jacobiProductEvenFactor] using hzero
    linear_combination -hzero'
  rw [h_eq, norm_one] at hqpow_lt
  norm_num at hqpow_lt

/-- The finite even-factor product is the q-Pochhammer `(q²; q²)_N`. -/
theorem qPochhammer_qsq_eq_jacobiProductEvenPartial (q : ℂ) (N : ℕ) :
    qPochhammer (q ^ 2) N =
      ∏ n ∈ Finset.range N, jacobiProductEvenFactor q n := by
  induction N with
  | zero =>
      simp [jacobiProductEvenFactor]
  | succ N ih =>
      rw [qPochhammer_succ, Finset.prod_range_succ, ← ih]
      congr 1
      simp [jacobiProductEvenFactor]
      rw [pow_mul]



/-- The finite q-Pochhammer `(q²; q²)_N` tends to the even-factor product. -/
theorem tendsto_qPoch_qsq (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop
      (𝓝 (∏' n : ℕ, jacobiProductEvenFactor q n)) := by
  have h := (multipliable_jacobiProductEvenFactor q hq).tendsto_prod_tprod_nat
  simpa [qPochhammer_qsq_eq_jacobiProductEvenPartial] using h

/-- The even-factor infinite product is nonzero for `‖q‖ < 1`. -/
theorem tprod_jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, jacobiProductEvenFactor q n) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (2 * (n + 1))) ?_ ?_
  · intro n
    simpa [jacobiProductEvenFactor, sub_eq_add_neg] using
      jacobiProductEvenFactor_ne_zero q hq n
  · simpa using summable_norm_jacobiProduct_first_tail q hq

/-- Each odd `ℕ`-indexed product component is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductOddFactor (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductOddFactor q c n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_odd_tail q c hq)
  simpa [jacobiProductOddFactor] using h

/-- The full Nat-indexed product factor is multipliable for `‖q‖ < 1`. -/
theorem multipliable_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductNatFactor q z n := by
  have h0 := multipliable_jacobiProductEvenFactor q hq
  have h1 := multipliable_jacobiProductOddFactor q z hq
  have h2 := multipliable_jacobiProductOddFactor q z⁻¹ hq
  exact ((h0.mul h1).mul h2).congr fun n => by
    simp [jacobiProductNatFactor, mul_assoc]





/-- The Nat-indexed product factors have product `jacobiInfiniteProduct`. -/
theorem hasProd_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => jacobiProductNatFactor q z n) (jacobiInfiniteProduct q z) := by
  have h := (multipliable_jacobiProductNatFactor q z hq).hasProd
  rw [jacobiInfiniteProduct_eq_tprod_natFactor q z]
  exact h

/-- The zero-based finite products converge to the infinite product side. -/
theorem tendsto_jacobiProductPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiProductPartial q z N) atTop
      (𝓝 (jacobiInfiniteProduct q z)) := by
  have h := (hasProd_jacobiProductNatFactor q z hq).tendsto_prod_nat
  simpa [jacobiProductPartial] using h

/-- The series-side definition is the sum of a genuinely summable family. -/
theorem hasSum_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z) :=
  (summable_jacobiInfiniteSeries_terms q z hq).hasSum

/-- The symmetric finite partial sums converge to the bilateral series side. -/
theorem tendsto_jacobiSeriesSymmetricPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z)) := by
  have hsum := hasSum_jacobiInfiniteSeries_terms q z hq
  have hsym : HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z)
      (SummationFilter.symmetricIcc ℤ) := by
    exact hsum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop
  simpa [jacobiSeriesSymmetricPartial] using
    (SummationFilter.hasSum_symmetricIcc_iff.mp hsym)

/-- The nonzero symmetric term pairs converge to the bilateral series with the zero term removed. -/
theorem tendsto_jacobiSeriesSymmetricPairPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) := by
  have h : Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - (1 : ℂ)) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) :=
    (tendsto_jacobiSeriesSymmetricPartial q z hq).sub tendsto_const_nhds
  have hcongr : (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - 1) =
      fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N := by
    funext N
    rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
    ring
  simpa [hcongr] using h

/-- The negative-index half of the symmetric nonzero pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm_neg (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z⁻¹ hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast (z⁻¹) (n + 1), inv_zpow']
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((-(((n + 1 : ℕ) : ℤ))) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]
    ring]

/-- The positive-index half of the symmetric nonzero pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm_pos (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast z (n + 1)]
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((((n + 1 : ℕ) : ℤ)) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]]

/-- The sequence of symmetric nonzero Jacobi series pairs is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n := by
  have hneg := summable_jacobiSeriesSymmetricPairTerm_neg q z hq
  have hpos := summable_jacobiSeriesSymmetricPairTerm_pos q z hq
  simpa [jacobiSeriesSymmetricPairTerm] using hneg.add hpos

/-- The norm majorant of the symmetric pair terms is summable for `‖q‖ < 1`. -/
theorem summable_jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairNormMajorant q z n := by
  have hneg := (summable_jacobiSeriesSymmetricPairTerm_neg q z hq).norm
  have hpos := (summable_jacobiSeriesSymmetricPairTerm_pos q z hq).norm
  simpa [jacobiSeriesSymmetricPairNormMajorant] using hneg.add hpos



/-- The infinite sum of symmetric nonzero pairs is the bilateral series with the zero term removed. -/
theorem hasSum_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n)
      (jacobiInfiniteSeries q z - 1) := by
  have hsumm := summable_jacobiSeriesSymmetricPairTerm q z hq
  exact (hsumm.hasSum_iff_tendsto_nat).mpr (by
    simpa [jacobiSeriesSymmetricPairPartial] using
      tendsto_jacobiSeriesSymmetricPairPartial q z hq)

/--
The symmetric pair tail beginning at pair index `M` is exactly the bilateral
series tail outside the symmetric partial `[-M, M]`.
-/
theorem hasSum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
      (jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M) := by
  have hfull := hasSum_jacobiSeriesSymmetricPairTerm q z hq
  have htail :
      HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
        ((jacobiInfiniteSeries q z - 1) -
          ∑ n ∈ Finset.range M, jacobiSeriesSymmetricPairTerm q z n) :=
    (hasSum_nat_add_iff' M).mpr hfull
  convert htail using 1
  rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
  simp [jacobiSeriesSymmetricPairPartial]
  ring

/-- Tsum form of the symmetric pair tail outside `[-M, M]`. -/
theorem tsum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    (∑' n : ℕ, jacobiSeriesSymmetricPairTerm q z (n + M)) =
      jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M :=
  (hasSum_jacobiSeriesSymmetricPairTerm_tail q z hq M).tsum_eq



























private theorem jacobiInfiniteProduct_zero_factor (z : ℂ) (n : ℕ+) :
    (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1)) = 1 := by
  have hnpos : 0 < n.val := n.property
  have heven : 2 * n.val ≠ 0 := by omega
  have hodd : 2 * n.val - 1 ≠ 0 := by omega
  simp [heven, hodd]

/-- At `q = 0`, the product side of Jacobi's triple product is identically `1`. -/
theorem jacobiInfiniteProduct_zero (z : ℂ) : jacobiInfiniteProduct 0 z = 1 := by
  rw [jacobiInfiniteProduct]
  rw [show (fun n : ℕ+ => (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1))) = (fun _ : ℕ+ => (1 : ℂ)) by
    funext n
    exact jacobiInfiniteProduct_zero_factor z n]
  exact tprod_one

/-- At `q = 0`, the bilateral series side of Jacobi's triple product is `1`. -/
theorem jacobiInfiniteSeries_zero (z : ℂ) : jacobiInfiniteSeries 0 z = 1 := by
  rw [jacobiInfiniteSeries]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    have hs : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [zero_zpow (n ^ 2) hs]
    simp

/-- The Jacobi triple product identity is closed in the degenerate case `q = 0`. -/
theorem jacobiTripleProduct_q_zero (z : ℂ) :
    jacobiInfiniteProduct 0 z = jacobiInfiniteSeries 0 z := by
  rw [jacobiInfiniteProduct_zero, jacobiInfiniteSeries_zero]

end InfiniteForms

end Ch02
end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 3 — Part I: Second proof (Gaussian polynomials and the q-binomial theorem)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 3, pp. 11–20.)

Gaussian (q-binomial) coefficients are defined in `Basic.lean`. This file
states and proves the finite q-binomial theorem
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

The main theorem is proved by induction from the defining q-Pascal recursion
for Gaussian binomial coefficients.
-/

namespace RNotesQseries
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]





end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Left side of the finite q-binomial theorem. -/
def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

/-- A single term on the right side of the finite q-binomial theorem. -/
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

/-- Right side of the finite q-binomial theorem (closed-form finite sum). -/
def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]

@[simp] theorem qBinomialLHS_one (q x : R) : qBinomialLHS q x 1 = 1 + x := by
  simp [qBinomialLHS]

@[simp] theorem qBinomialRHS_one (q x : R) : qBinomialRHS q x 1 = 1 + x := by
  simp [qBinomialRHS, qBinomialTerm, gaussianBinom, natSum]



lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

/-- The repository's inclusive `natSum` agrees with the usual Finset range sum. -/
theorem natSum_eq_sum_range (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero =>
      simp [natSum]
  | succ N ih =>
      rw [natSum_succ, ih]
      simp [Finset.sum_range_succ, Nat.add_assoc]

lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

lemma gaussianBinom_pascal_alt (q : R) :
    ∀ (n k : Nat), k ≤ n →
      gaussianBinom q (Nat.succ n) (Nat.succ k) =
        q ^ Nat.succ k * gaussianBinom q n (Nat.succ k) +
        gaussianBinom q n k
  | 0, 0, _ => by simp [gaussianBinom]
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, k, hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hklt
      · simp [gaussianBinom]
      · have hkn : k ≤ n := by omega
        cases k with
        | zero =>
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) 1 =
                  gaussianBinom q (Nat.succ n) 1 + q ^ Nat.succ n := by
                simp [gaussianBinom]
              _ = (q * gaussianBinom q n 1 + 1) + q ^ Nat.succ n := by
                rw [gaussianBinom_pascal_alt q n 0 (by omega)]
                simp
              _ = q * (gaussianBinom q n 1 + q ^ n) + 1 := by
                rw [pow_succ]
                ring
              _ = q ^ 1 * gaussianBinom q (Nat.succ n) 1 +
                  gaussianBinom q (Nat.succ n) 0 := by
                simp [gaussianBinom]
        | succ j =>
            have hjn : j ≤ n := by omega
            have hsjn : Nat.succ j ≤ n := by omega
            have hpow_left :
                q ^ (n - j) * q ^ Nat.succ j = q ^ Nat.succ n := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_right :
                q ^ Nat.succ (Nat.succ j) * q ^ (n - Nat.succ j) =
                  q ^ Nat.succ n := by
              rw [mul_comm, ← pow_add]
              congr 1
              omega
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) (Nat.succ (Nat.succ j)) =
                  gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    q ^ (n - j) * gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom, Nat.succ_sub_succ_eq_sub]
              _ =
                  (q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q n (Nat.succ (Nat.succ j)) +
                    gaussianBinom q n (Nat.succ j)) +
                    q ^ (n - j) *
                      (q ^ Nat.succ j * gaussianBinom q n (Nat.succ j) +
                        gaussianBinom q n j) := by
                rw [gaussianBinom_pascal_alt q n (Nat.succ j) hsjn]
                rw [gaussianBinom_pascal_alt q n j hjn]
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                    (gaussianBinom q n (Nat.succ (Nat.succ j)) +
                      q ^ (n - Nat.succ j) * gaussianBinom q n (Nat.succ j)) +
                    (gaussianBinom q n (Nat.succ j) +
                  q ^ (n - j) * gaussianBinom q n j) := by
                repeat rw [mul_add]
                repeat rw [← mul_assoc]
                rw [hpow_left, hpow_right]
                ring
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom]



lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]







lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

lemma qBinomialTerm_succ_eq_shift_part (q x : R) (n k : Nat) :
    gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n (Nat.succ k) := by
  simp [qBinomialTerm]

lemma qBinomialTerm_mul_part (q x : R) (n k : Nat) (hk : k ≤ n) :
    (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n k * (x * q ^ n) := by
  have htri : (Nat.succ k) * k / 2 = k * (k - 1) / 2 + k := by
    simpa [Nat.succ_eq_add_one] using Nat.triangle_succ k
  simp [qBinomialTerm, pow_succ, htri]
  rw [pow_add]
  have hn : n - k + k = n := Nat.sub_add_cancel hk
  calc
    q ^ (n - k) * gaussianBinom q n k * (q ^ (k * (k - 1) / 2) * q ^ k) *
          (x ^ k * x) =
        gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k *
          (x * (q ^ (n - k) * q ^ k)) := by
      ring
    _ = gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k * (x * q ^ n) := by
      rw [← pow_add, hn]

lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

lemma natSum_shift_qBinomialTerm_eq_tail (q x : R) (n : Nat) :
    natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n =
      natSum (fun k =>
        gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k) n := by
  exact natSum_congr_le n (fun k _ => by rw [qBinomialTerm_succ_eq_shift_part])

lemma qBinomialRHS_succ (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) = qBinomialRHS q x n * (1 + x * q ^ n) := by
  rw [qBinomialRHS_succ_eq_one_add_shift q x n]
  rw [natSum_congr_le n (fun k _ => qBinomialTerm_succ_row_succ q x n k)]
  rw [natSum_add]
  rw [← natSum_shift_qBinomialTerm_eq_tail q x n]
  rw [natSum_congr_le n (fun k hk => qBinomialTerm_mul_part q x n k hk)]
  rw [natSum_mul_right]
  change
    1 + (natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n +
      qBinomialRHS q x n * (x * q ^ n)) =
        qBinomialRHS q x n * (1 + x * q ^ n)
  rw [qBinomialRHS_eq_one_add_shift q x n]
  ring

/--
The finite q-binomial theorem:
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

-/
theorem finiteQBinomialTheorem (q x : R) (n : Nat) :
    qBinomialLHS q x n = qBinomialRHS q x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qBinomialLHS, qBinomialRHS_succ, ih]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

/-- Gaussian binomial closed form in product form:
`[n,m]_q (q;q)_m (q;q)_{n-m} = (q;q)_n`. -/
theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

/-- Centered product form for the Gaussian coefficient `[2n, n+r]_q`. -/
theorem gaussianBinom_center_add_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n + r) * qPochhammer q (n + r) *
        qPochhammer q (n - r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n + r) (by omega)
  simpa [show 2 * n - (n + r) = n - r by omega] using h

/-- Centered product form for the Gaussian coefficient `[2n, n-r]_q`. -/
theorem gaussianBinom_center_sub_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n - r) * qPochhammer q (n - r) *
        qPochhammer q (n + r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n - r) (by omega)
  simpa [show 2 * n - (n - r) = n + r by omega] using h



/-- Multiplicative splitting of the finite q-Pochhammer symbol:
`(a; q)_{m+n} = (a; q)_m (a q^m; q)_n`. -/
theorem qPoch_add (q a : R) (m n : Nat) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, qPoch_succ, ih, qPoch_succ]
      rw [pow_add]
      ring

/-- Split `(a; q)_n` at an intermediate index `k ≤ n`. -/
theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)



lemma qBinomialLHS_neg_eq_qPoch (q z : R) :
    ∀ n : Nat, qBinomialLHS q (-z) n = qPoch z q n
  | 0 => by
      simp [qBinomialLHS]
  | Nat.succ n => by
      rw [qBinomialLHS, qPoch_succ, qBinomialLHS_neg_eq_qPoch q z n]
      ring

/-- Chan's q-binomial theorem (Theorem 3.2):
`(z; q)_n = ∑ [n,k]_q (-1)^k q^{k(k-1)/2} z^k`. -/
theorem qBinomialTheorem_chanForm (q z : R) (n : Nat) :
    qPoch z q n =
      natSum (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
  have h := finiteQBinomialTheorem q (-z) n
  rw [qBinomialLHS_neg_eq_qPoch q z n] at h
  calc
    qPoch z q n = qBinomialRHS q (-z) n := h
    _ = natSum
        (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
      unfold qBinomialRHS qBinomialTerm
      exact natSum_congr_le n (fun k _ => by
        rw [show (-z) ^ k = (-1 : R) ^ k * z ^ k by
          rw [show -z = (-1 : R) * z by ring]
          rw [mul_pow]]
        ring)

end CommRing

section ComplexLimits

open Filter
open scoped Topology

/-- Finite `(q²;q²)_N` factors are nonzero for `‖q‖ < 1`. -/
theorem qPochhammer_qsq_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    qPochhammer (q ^ 2) N ≠ 0 := by
  rw [Ch02.qPochhammer_qsq_eq_jacobiProductEvenPartial]
  exact Finset.prod_ne_zero_iff.mpr fun n _ => Ch02.jacobiProductEvenFactor_ne_zero q hq n

/--
Ratio form for the centered coefficient `[2N, N+r]_{q²}`, after multiplying by
the finite even q-Pochhammer factor.
-/
theorem qPoch_mul_gaussian_center_add_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r)) := by
  have hcenter := gaussianBinom_center_add_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N + r))
      (qPochhammer_qsq_ne_zero q hq (N - r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) *
      (qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N + r) * qPochhammer (q ^ 2) (N + r) *
          qPochhammer (q ^ 2) (N - r)) by ring]
  rw [hcenter]

/--
Ratio form for the centered coefficient `[2N, N-r]_{q²}`, after multiplying by
the finite even q-Pochhammer factor.
-/
theorem qPoch_mul_gaussian_center_sub_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r)) := by
  have hcenter := gaussianBinom_center_sub_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N - r))
      (qPochhammer_qsq_ne_zero q hq (N + r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) *
      (qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - r) * qPochhammer (q ^ 2) (N - r) *
          qPochhammer (q ^ 2) (N + r)) by ring]
  rw [hcenter]

/-- The finite even q-Pochhammer factors have uniformly bounded norms. -/
private theorem exists_qPoch_qsq_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖qPoch (q ^ 2) (q ^ 2) n‖ ≤ B := by
  have hlim := (Ch02.tendsto_qPoch_qsq q hq).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖qPoch (q ^ 2) (q ^ 2) n‖) :=
    hlim.bddAbove_range
  rcases hbdd with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

/-- The inverses of the finite even q-Pochhammer factors have uniformly bounded norms. -/
private theorem exists_qPoch_qsq_inv_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ D := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hlim : Tendsto (fun n : ℕ => qPoch (q ^ 2) (q ^ 2) n) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have hinv := (hlim.inv₀ hA_ne).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖) :=
    hinv.bddAbove_range
  rcases hbdd with ⟨D, hD⟩
  refine ⟨max D 0, le_max_right _ _, fun n => ?_⟩
  exact (hD (Set.mem_range_self n)).trans (le_max_left _ _)

/--
The centered Gaussian coefficients, after multiplication by `(q²;q²)_N`, are
uniformly bounded in both `N` and the centered offset `r`.
-/
theorem exists_qPoch_mul_gaussian_center_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N r : ℕ, r ≤ N →
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)‖ ≤ C ∧
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)‖ ≤ C := by
  rcases exists_qPoch_qsq_norm_bound q hq with ⟨B, hB_nonneg, hB⟩
  rcases exists_qPoch_qsq_inv_norm_bound q hq with ⟨D, hD_nonneg, hD⟩
  refine ⟨B * B * D * D, by positivity, fun N r hr => ?_⟩
  have hnum : ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul (hB N) (hB (2 * N)) (norm_nonneg _) hB_nonneg
  have hnum_nonneg : 0 ≤ B * B := mul_nonneg hB_nonneg hB_nonneg
  have hden_add :
      ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N - r)) (hD (N + r)) (norm_nonneg _) hD_nonneg
  have hden_sub :
      ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N + r)) (hD (N - r)) (norm_nonneg _) hD_nonneg
  constructor
  · rw [qPoch_mul_gaussian_center_add_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_add (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring
  · rw [qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_sub (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring

/-- The subsequence `(q²;q²)_{2N}` tends to the even infinite product. -/
theorem tendsto_qPoch_qsq_two_mul (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 (∏' n : ℕ, Ch02.jacobiProductEvenFactor q n)) := by
  have h2idx : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    exact tendsto_atTop_mono (f := fun N : ℕ => N) (g := fun N => 2 * N)
      (fun N => Nat.le_mul_of_pos_left N (by norm_num : 0 < 2)) tendsto_id
  exact (Ch02.tendsto_qPoch_qsq q hq).comp h2idx

/--
For fixed `r`, the centered positive coefficient in the finite JTP limit has
coefficient limit `1`.
-/
theorem tendsto_qPoch_mul_gaussian_center_add (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hadd.mul hsub) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_add_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

/--
For fixed `r`, the centered negative coefficient in the finite JTP limit has
coefficient limit `1`.
-/
theorem tendsto_qPoch_mul_gaussian_center_sub (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hsub.mul hadd) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

/--
For a fixed nonzero symmetric pair height `r + 1`, the Gaussian-weighted finite
JTP pair converges to Chapter 2's symmetric series pair term.
-/
theorem tendsto_qPoch_mul_gaussian_center_pair (q z : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
            z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
          gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
            z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  have hneg := (tendsto_qPoch_mul_gaussian_center_sub q hq (r + 1)).mul_const
    (z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2))
  have hpos := (tendsto_qPoch_mul_gaussian_center_add q hq (r + 1)).mul_const
    (z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))
  convert hneg.add hpos using 1
  · ext N
    ring
  · simp [Ch02.jacobiSeriesSymmetricPairTerm]

/-- The first `M` Gaussian-weighted symmetric nonzero pairs from the finite JTP RHS. -/
noncomputable def gaussianWeightedPairTerm (q z : ℂ) (N r : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
      z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
    gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
      z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2)

/-- Wrapped form of the fixed Gaussian-weighted pair limit. -/
theorem tendsto_qPoch_mul_gaussianWeightedPairTerm (q z : ℂ) (hq : ‖q‖ < 1)
    (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N r) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  simpa [gaussianWeightedPairTerm] using tendsto_qPoch_mul_gaussian_center_pair q z hq r

/-- The first `M` Gaussian-weighted symmetric nonzero pairs from the finite JTP RHS. -/
noncomputable def gaussianWeightedPairPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  ∑ r ∈ Finset.range M, gaussianWeightedPairTerm q z N r

@[simp] theorem gaussianWeightedPairPartial_zero (q z : ℂ) (N : ℕ) :
    gaussianWeightedPairPartial q z N 0 = 0 := by
  simp [gaussianWeightedPairPartial]



/-- The tail of Gaussian-weighted symmetric nonzero pairs from indices `M, ..., K - 1`. -/
noncomputable def gaussianWeightedPairTail (q z : ℂ) (N M K : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico M K, gaussianWeightedPairTerm q z N r

/--
The zero-extended shifted Gaussian tail summand. For fixed lower index `M`,
the moving finite tail `M ≤ r < N` is represented by the `k`-indexed summand
with `r = M + k`, extended by zero once `M + k ≥ N`.
-/
noncomputable def gaussianWeightedTailSummand (q z : ℂ) (N M k : ℕ) : ℂ :=
  if M + k < N then
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k)
  else
    0

/--
Uniform domination of the zero-extended Gaussian tail summands by Chapter 2's
two-term symmetric-pair norm majorant.
-/
theorem exists_gaussianWeightedTailSummand_pairMajorant_bound (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
  rcases exists_qPoch_mul_gaussian_center_norm_bound q hq with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, Eventually.of_forall fun N k => ?_⟩
  by_cases hlt : M + k < N
  · have hMk : M + k = k + M := by omega
    have hoff : k + M + 1 ≤ N := by omega
    have hcoeff := hC N (k + M + 1) hoff
    let negTerm : ℂ :=
      z ^ (-(((k + M + 1 : ℕ) : ℤ))) * q ^ ((-(((k + M + 1 : ℕ) : ℤ))) ^ 2)
    let posTerm : ℂ :=
      z ^ (((k + M + 1 : ℕ) : ℤ)) * q ^ ((((k + M + 1 : ℕ) : ℤ)) ^ 2)
    let coeffNeg : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - (k + M + 1))
    let coeffPos : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + (k + M + 1))
    have hterm :
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (k + M) =
          coeffNeg * negTerm + coeffPos * posTerm := by
      dsimp [coeffNeg, coeffPos, negTerm, posTerm]
      simp [gaussianWeightedPairTerm]
      ring
    rw [gaussianWeightedTailSummand, if_pos hlt, hMk, hterm]
    calc
      ‖coeffNeg * negTerm + coeffPos * posTerm‖
          ≤ ‖coeffNeg * negTerm‖ + ‖coeffPos * posTerm‖ :=
        norm_add_le _ _
      _ ≤ C * ‖negTerm‖ + C * ‖posTerm‖ := by
        have hneg : ‖coeffNeg * negTerm‖ ≤ C * ‖negTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.2 (norm_nonneg _)
        have hpos : ‖coeffPos * posTerm‖ ≤ C * ‖posTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.1 (norm_nonneg _)
        exact add_le_add
          hneg hpos
      _ = C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
        dsimp [negTerm, posTerm]
        rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
        rw [mul_add]
        norm_num [Int.natCast_add]
  · rw [gaussianWeightedTailSummand, if_neg hlt, norm_zero]
    exact mul_nonneg hC_nonneg (by
      rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
      positivity)

/-- Pointwise limit of each zero-extended shifted Gaussian tail summand. -/
theorem tendsto_gaussianWeightedTailSummand (q z : ℂ) (hq : ‖q‖ < 1)
    (M k : ℕ) :
    Tendsto (fun N : ℕ => gaussianWeightedTailSummand q z N M k) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z (M + k))) := by
  have hbase := tendsto_qPoch_mul_gaussianWeightedPairTerm q z hq (M + k)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (M + k)] with N hN
  simp [gaussianWeightedTailSummand, hN]

/-- The moving Gaussian tail as a shifted range sum. -/
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M),
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k) := by
  simp only [gaussianWeightedPairTail, Finset.mul_sum]
  rw [Finset.sum_Ico_eq_sum_range]

/-- The moving Gaussian tail as a shifted range sum of zero-extended summands. -/
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M), gaussianWeightedTailSummand q z N M k := by
  rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hklt : k < N - M := by simpa using hk
  have hMN : M + k < N := by omega
  simp [gaussianWeightedTailSummand, hMN]

/-- Tsum form of the zero-extended shifted Gaussian tail summands. -/
theorem tsum_gaussianWeightedTailSummand (q z : ℂ) (N M : ℕ) :
    (∑' k : ℕ, gaussianWeightedTailSummand q z N M k) =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [tsum_eq_sum (s := Finset.range (N - M))]
  · rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum]
  · intro k hk
    have hkge : N - M ≤ k := by simpa using hk
    have hnot : ¬ M + k < N := by omega
    simp [gaussianWeightedTailSummand, hnot]

/--
Splitting the full `N`-pair Gaussian block into its first `M` pairs and the
remaining finite tail.
-/
theorem gaussianWeightedPairPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedPairPartial q z N N =
      gaussianWeightedPairPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedPairPartial, gaussianWeightedPairTail]
  exact (Finset.sum_range_add_sum_Ico _ hMN).symm



/--
For fixed `M`, the first `M` Gaussian-weighted finite-JTP pairs converge to
Chapter 2's symmetric pair partial after multiplication by `(q²;q²)_N`.
-/
theorem tendsto_qPoch_mul_gaussianWeightedPairPartial (q z : ℂ) (hq : ‖q‖ < 1)
    (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairPartial q z M)) := by
  simpa [gaussianWeightedPairPartial, gaussianWeightedPairTerm,
    Ch02.jacobiSeriesSymmetricPairPartial, Finset.mul_sum]
    using tendsto_finset_sum (Finset.range M)
      (fun r _ => tendsto_qPoch_mul_gaussian_center_pair q z hq r)

/-- The centered term plus the first `M` Gaussian-weighted symmetric nonzero pairs. -/
noncomputable def gaussianWeightedSymmetricPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) N + gaussianWeightedPairPartial q z N M

/--
Splitting the full centered Gaussian block into a fixed symmetric core and its
remaining finite nonzero-pair tail.
-/
theorem gaussianWeightedSymmetricPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedSymmetricPartial q z N N =
      gaussianWeightedSymmetricPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedSymmetricPartial]
  rw [gaussianWeightedPairPartial_eq_add_tail q z hMN]
  ring

/--
For fixed `M`, the centered Gaussian-weighted finite-JTP block converges to
Chapter 2's symmetric series partial after multiplication by `(q²;q²)_N`.
-/
theorem tendsto_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPartial q z M)) := by
  have hzero := tendsto_qPoch_mul_gaussian_center_add q hq 0
  have hpairs := tendsto_qPoch_mul_gaussianWeightedPairPartial q z hq M
  convert hzero.add hpairs using 1
  · ext N
    simp [gaussianWeightedSymmetricPartial]
    ring
  · rw [Ch02.jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]

/-- A single Gaussian-weighted Laurent summand after the finite-JTP substitution. -/
noncomputable def gaussianWeightedLaurentSummand (q z : ℂ) (N k : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) k * z ^ ((k : Int) - (N : Int)) *
    q ^ (((k : Int) - (N : Int)) ^ 2)

/--
The full centered symmetric Gaussian block is exactly the weighted Laurent
`natSum` over `k = 0, ..., 2N`, just reordered into symmetric pairs.
-/
theorem gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum (q z : ℂ) (N : ℕ) :
    gaussianWeightedSymmetricPartial q z N N =
      natSum (gaussianWeightedLaurentSummand q z N) (2 * N) := by
  rw [natSum_eq_sum_range]
  rw [show 2 * N + 1 = N + (N + 1) by omega]
  rw [Finset.sum_range_add]
  rw [Finset.sum_range_succ']
  rw [← Finset.sum_range_reflect (gaussianWeightedLaurentSummand q z N) N]
  simp only [gaussianWeightedSymmetricPartial, gaussianWeightedPairPartial,
    gaussianWeightedPairTerm, gaussianWeightedLaurentSummand]
  rw [Finset.sum_add_distrib]
  have hleft :
      (∑ j ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - 1 - j) *
          z ^ ((↑(N - 1 - j) : Int) - ↑N) * q ^ (((↑(N - 1 - j) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
          z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrlt : r < N := by simpa using hr
    have hidx : N - 1 - r = N - (r + 1) := by omega
    have hcast : ((N - (r + 1) : ℕ) : ℤ) - (N : ℤ) =
        -(((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hidx, hcast]
  have hright :
      (∑ k ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (k + 1)) *
          z ^ ((↑(N + (k + 1)) : Int) - ↑N) * q ^ (((↑(N + (k + 1)) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
          z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    have hcast : ((N + (r + 1) : ℕ) : ℤ) - (N : ℤ) = (((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hcast]
  rw [hleft, hright]
  simp
  ring

end ComplexLimits

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

/--
The `k`-indexed summand for Chan's finite Jacobi triple product.

This encodes the bilateral index `l = k - n`, with `k = 0, ..., 2n`.
Using the integer power `(-z) ^ l` keeps the negative Laurent monomials
instead of truncating negative indices through `Int.toNat`.
-/
def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

/--
The finite bilateral sum in Chan Eq (3.15), encoded as the ordinary finite
sum over `k = 0, ..., 2n` after the change of variables `l = k - n`.
-/
def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)









lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma one_sub_div_qpow_succ (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    1 - z / q ^ Nat.succ n =
      (-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n) := by
  have hqpow : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hz, hqpow]
  ring

lemma qPoch_substitute_div_qpow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) :
    ∀ n : Nat,
      qPoch (z / q ^ n) q n =
        (-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n
  | 0 => by
      simp [triangular]
  | Nat.succ n => by
      have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
      have hqpow_succ : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
      calc
        qPoch (z / q ^ Nat.succ n) q (Nat.succ n)
            = (1 - z / q ^ Nat.succ n) *
                qPoch ((z / q ^ Nat.succ n) * q) q n := by
              rw [qPoch_succ_front]
        _ = (1 - z / q ^ Nat.succ n) * qPoch (z / q ^ n) q n := by
              have harg : (z / q ^ Nat.succ n) * q = z / q ^ n := by
                rw [pow_succ]
                field_simp [hq, hqpow]
              rw [harg]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              qPoch (z / q ^ n) q n := by
              rw [one_sub_div_qpow_succ q z hz hq n]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              ((-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n) := by
              rw [qPoch_substitute_div_qpow q z hz hq n]
        _ = (-z) ^ Nat.succ n * (q ^ triangular (Nat.succ n))⁻¹ *
              qPoch (z⁻¹ * q) q (Nat.succ n) := by
              rw [qPoch_succ, triangular_succ_add]
              rw [pow_add]
              field_simp [hz, hq, hqpow, hqpow_succ]
              rw [pow_succ (-z) n, pow_succ q n]
              ring_nf

lemma qPoch_substitute_div_qpow_two_mul (q z : R) (hz : z ≠ 0) (hq : q ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) =
      (-z) ^ n * (q ^ triangular n)⁻¹ *
        (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
  have hsplit := qPoch_split q (z / q ^ n) (2 * n) n (by omega)
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
  have harg : (z / q ^ n) * q ^ n = z := by
    field_simp [hqpow]
  calc
    qPoch (z / q ^ n) q (2 * n)
        = qPoch (z / q ^ n) q n * qPoch ((z / q ^ n) * q ^ n) q (2 * n - n) := hsplit
    _ = qPoch (z / q ^ n) q n * qPoch z q n := by
          rw [harg]
          congr 1
          congr 1
          omega
    _ = (-z) ^ n * (q ^ triangular n)⁻¹ *
          (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
          rw [qPoch_substitute_div_qpow q z hz hq n]
          ring

/--
Rearranged finite reflection identity for the centered product
`(z / q^n; q)_{2n}`.  This is the division-free form of
`qPoch_substitute_div_qpow_two_mul`.
-/
theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

/-! ### Summand and sum identities for the finite Jacobi triple product -/

/-- `(-z)^(n:Nat) * (-z)^((k:Int) - (n:Int)) = (-z)^(k:Nat)` when `z ≠ 0`. -/
private lemma neg_z_zpow_shift (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

/-- The integer `l * (l - 1) / 2` is non-negative. -/
private lemma int_l_mul_l_sub_one_div_two_nonneg (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

/-- Two divides any product of consecutive integers. -/
private lemma int_two_dvd_mul_pred (l : Int) : (2 : Int) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

/-- Key Nat-level exponent identity for the finite JTP:
`(l*(l-1)/2).toNat + n*k = k*(k-1)/2 + triangular n` where `l = k - n`. -/
private lemma finiteJTP_exponent_shift (n k : Nat) :
    ((((k : Int) - (n : Int)) * (((k : Int) - (n : Int)) - 1) / 2).toNat) + n * k =
      k * (k - 1) / 2 + triangular n := by
  set l : Int := (k : Int) - (n : Int)
  have hl_nn : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  apply Nat.cast_injective (R := Rat)
  have hE_cast :
      (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
        (l : Rat) * ((l : Rat) - 1) / 2) := by
    have hto_int : (((l * (l - 1) / 2 : Int).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nn
    have hto_rat :
        (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
          ((l * (l - 1) / 2 : Int) : Rat)) := by
      exact_mod_cast hto_int
    rw [hto_rat]
    rw [Int.cast_div (int_two_dvd_mul_pred l)
      (by norm_num : ((2 : Int) : Rat) ≠ 0)]
    push_cast
    ring
  have hk_cast :
      (((k * (k - 1) / 2 : Nat) : Rat) =
        (k : Rat) * ((k : Rat) - 1) / 2) := by
    rw [← Nat.choose_two_right k]
    rw [Nat.cast_choose_two Rat k]
  have htri_cast :
      ((triangular n : Nat) : Rat) = (n : Rat) * ((n : Rat) + 1) / 2 := by
    rw [show triangular n = Nat.choose (n + 1) 2 by
      rw [Nat.choose_two_right]
      simp [triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two Rat (n + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hE_cast, hk_cast, htri_cast]
  subst l
  push_cast
  ring

/-- Each summand of `finiteJTPRHS`, multiplied by `(-z)^n`, equals the
corresponding q-binomial theorem term (at `z/q^n`) times `q^{tri n}`. -/
private lemma summand_shift (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n k : Nat) :
    (-z) ^ n * finiteJTPSummand q z n k =
      gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) * (-1) ^ k *
        (z / q ^ n) ^ k * q ^ (triangular n) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hqtri : q ^ (triangular n) ≠ 0 := pow_ne_zero _ hq
  -- Step 1: (-z)^n * (-z)^l = (-z)^k
  have hzpow : (-z) ^ n * (-z) ^ l = (-z) ^ k := neg_z_zpow_shift z hz n k
  -- Step 2: (-z)^k = (-1)^k * z^k
  have hneg_z_k : (-z : R) ^ k = (-1 : R) ^ k * z ^ k := by
    rw [show (-z : R) = (-1 : R) * z from by ring, mul_pow]
  -- Step 3: (z/q^n)^k = z^k / q^{nk}
  have hdiv_k : (z / q ^ n) ^ k = z ^ k / q ^ (n * k) := by
    rw [div_pow, ← pow_mul]
  -- Step 4: Exponent identity
  have hexp := finiteJTP_exponent_shift n k
  -- Combine: LHS = gauss * q^{toNat} * (-z)^n * (-z)^l = gauss * q^{toNat} * (-1)^k * z^k
  -- RHS = gauss * q^{k(k-1)/2} * (-1)^k * z^k / q^{nk} * q^{tri n}
  -- So need: q^{toNat} = q^{k(k-1)/2 + tri n - nk}
  -- which is: q^{toNat + nk} = q^{k(k-1)/2 + tri n}
  -- which is hexp
  rw [hdiv_k]
  field_simp [hqn, hqnk, hqtri]
  calc
    (-z) ^ n * gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
          (-z) ^ l * q ^ (n * k)
        = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            (q ^ (l * (l - 1) / 2).toNat * q ^ (n * k)) := by
          rw [show (-z) ^ n * gaussianBinom q (2 * n) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (n * k) =
              gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
                ((-z) ^ n * (-z) ^ l) * q ^ (n * k) by ring]
          rw [hzpow, hneg_z_k]
          ring
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ ((l * (l - 1) / 2).toNat + n * k) := by
          rw [pow_add]
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ (k * (k - 1) / 2 + triangular n) := by
          rw [show (l * (l - 1) / 2).toNat + n * k =
            k * (k - 1) / 2 + triangular n from by simpa [l] using hexp]
    _ = gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k * q ^ triangular n := by
          rw [pow_add]
          ring

/--
After the substitution `q ↦ q²`, `z ↦ -zq`, a finite-JTP summand is exactly
the Laurent monomial `z^l q^{l²}` times the finite Gaussian factor, where
`l = k - n`.
-/
theorem finiteJTPSummand_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n k : Nat) :
    finiteJTPSummand (q ^ 2) (-(z * q)) n k =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
        q ^ (((k : Int) - (n : Int)) ^ 2) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hl_nonneg : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  have htwo : (2 : Int) ∣ l * (l - 1) := int_two_dvd_mul_pred l
  have hpow : (q ^ 2) ^ (l * (l - 1) / 2).toNat = q ^ (l * (l - 1)) := by
    have hto : (((l * (l - 1) / 2).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nonneg
    rw [← zpow_natCast (q ^ 2) (l * (l - 1) / 2).toNat]
    rw [hto]
    change (q ^ (2 : ℤ)) ^ (l * (l - 1) / 2) = q ^ (l * (l - 1))
    rw [← zpow_mul q (2 : ℤ) (l * (l - 1) / 2)]
    congr 1
    have hdiv := Int.ediv_mul_cancel htwo
    omega
  rw [hpow]
  rw [show -(-(z * q)) = z * q by ring]
  rw [mul_zpow]
  rw [show gaussianBinom (q ^ 2) (2 * n) k * q ^ (l * (l - 1)) * (z ^ l * q ^ l) =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ l * (q ^ (l * (l - 1)) * q ^ l) by
    ring]
  rw [← zpow_add₀ hq]
  congr 2
  ring

/-- The finite-JTP RHS after `q ↦ q²`, `z ↦ -zq` as a weighted symmetric Laurent sum. -/
theorem finiteJTPRHS_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n : Nat) :
    finiteJTPRHS (q ^ 2) (-(z * q)) n =
      natSum (fun k =>
        gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
          q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  unfold finiteJTPRHS
  exact natSum_congr_le (2 * n) fun k _ => finiteJTPSummand_qsq_neg_zq q z hq n k

/-- The core sum identity: `(-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}`. -/
private lemma finiteJTPRHS_mul_neg_z_pow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    (-z) ^ n * finiteJTPRHS q z n =
      qPoch (z / q ^ n) q (2 * n) * q ^ (triangular n) := by
  rw [qBinomialTheorem_chanForm q (z / q ^ n) (2 * n)]
  simp only [finiteJTPRHS]
  -- LHS = ∑ ((-z)^n * summand_k), RHS = (∑ chan_k) * q^{tri n} = ∑ (chan_k * q^{tri n})
  rw [← natSum_mul_left ((-z) ^ n)
    (fun k => finiteJTPSummand q z n k) (2 * n)]
  rw [← natSum_mul_right
    (fun k => gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
      (-1) ^ k * (z / q ^ n) ^ k) (q ^ triangular n) (2 * n)]
  exact natSum_congr_le (2 * n) fun k _ => summand_shift q z hz hq n k

/--
**The finite Jacobi triple product** (Chan, Theorem 3.3):
`(z; q)_n (z⁻¹ q; q)_n = ∑_{k=0}^{2n} [2n, k]_q  q^{(k−n)(k−n−1)/2} (−z)^{k−n}`.
-/
theorem finite_jacobi_triple_product (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    qPoch z q n * qPoch (z⁻¹ * q) q n = finiteJTPRHS q z n := by
  have hnz : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have hrefl := qPoch_reflection_two_mul_shifted q z hq hz n
  have hsum := finiteJTPRHS_mul_neg_z_pow q z hz hq n
  -- hrefl : qPoch(z/q^n, q, 2n) * q^{tri n} = (-z)^n * (z⁻¹q;q)_n * (z;q)_n
  -- hsum  : (-z)^n * finiteJTPRHS = qPoch(z/q^n, q, 2n) * q^{tri n}
  -- Therefore: (-z)^n * finiteJTPRHS = (-z)^n * (z;q)_n * (z⁻¹q;q)_n
  have h : (-z) ^ n * finiteJTPRHS q z n =
      (-z) ^ n * (qPoch z q n * qPoch (z⁻¹ * q) q n) := by
    rw [hsum, hrefl]; ring
  exact (mul_left_cancel₀ hnz h).symm

/--
Chapter 2's zero-based finite product is the even q-Pochhammer factor times
Chapter 3's finite JTP RHS after the substitution `q ↦ q²`, `z ↦ -zq`.
-/
theorem jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n * finiteJTPRHS (q ^ 2) (-(z * q)) n := by
  rw [Ch02.jacobiProductPartial_eq_qPoch]
  have hparam : (-(z * q))⁻¹ * q ^ 2 = -(z⁻¹ * q) := by
    field_simp [hq, hz]
  have hfinite := finite_jacobi_triple_product (q ^ 2) (-(z * q))
    (neg_ne_zero.mpr (mul_ne_zero hz hq)) (pow_ne_zero 2 hq) n
  rw [hparam] at hfinite
  rw [← hfinite]
  ring

/--
Chapter 2's finite product partial as the even q-Pochhammer factor times a
Gaussian-weighted symmetric Laurent sum. This is the finite-limit form needed
to pass from Chapter 3's finite JTP to Chapter 2's infinite JTP.
-/
theorem jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n *
        natSum (fun k =>
          gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
            q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  rw [jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS q z hq hz n]
  rw [finiteJTPRHS_qsq_neg_zq q z hq n]

/--
Chapter 2's finite product partial in the centered symmetric-block form that
matches the fixed symmetric partial convergence interface.
-/
theorem jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (N : Nat) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N N := by
  rw [jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum]
  congr 1

/--
Finite-JTP limit form split into a fixed centered symmetric block and the
remaining finite nonzero-pair tail.
-/
theorem jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) {N M : Nat} (hMN : M ≤ N) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_add_tail q z hMN]
  ring

/--
Reduction of the nonzero-`q` Jacobi triple product to the remaining Gaussian
tail limit from the finite-JTP approach.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z - Ch02.jacobiSeriesSymmetricPartial q z M))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hproduct := Ch02.tendsto_jacobiProductPartial q z hq_norm
  have hcore := tendsto_qPoch_mul_gaussianWeightedSymmetricPartial q z hq_norm M
  have hsum :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z)) := by
    have h := hcore.add htail
    simpa using h
  have hdecomp :
      (fun N : ℕ => Ch02.jacobiProductPartial q z N) =ᶠ[atTop]
        (fun N : ℕ =>
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
            qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) := by
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail q z hq hz hMN
  have hproduct_to_series : Tendsto (fun N : ℕ => Ch02.jacobiProductPartial q z N) atTop
      (𝓝 (Ch02.jacobiInfiniteSeries q z)) :=
    hsum.congr' hdecomp.symm
  exact tendsto_nhds_unique hproduct hproduct_to_series

/--
Equivalent finite-JTP reduction where the remaining Gaussian tail is required
to converge to the `tsum` of Chapter 2's symmetric pair tail.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' n : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (n + M)))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto q z hq_norm hq hz M ?_
  simpa [Ch02.tsum_jacobiSeriesSymmetricPairTerm_tail q z hq_norm M] using htail

/--
Dominated-convergence reduction for the finite-JTP Gaussian tail. It remains
to provide a summable bound for the zero-extended shifted tail summands.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_dominated (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (bound : ℕ → ℝ) (h_sum : Summable bound)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤ bound k) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have htail_tsum :
      Tendsto (fun N : ℕ => ∑' k : ℕ, gaussianWeightedTailSummand q z N M k) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) := by
    exact tendsto_tsum_of_dominated_convergence h_sum
      (fun k => by
        simpa [Nat.add_comm] using tendsto_gaussianWeightedTailSummand q z hq_norm M k)
      h_bound
  have htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) :=
    htail_tsum.congr' (Eventually.of_forall fun N =>
      tsum_gaussianWeightedTailSummand q z N M)
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum q z hq_norm hq hz M ?_
  simpa [Nat.add_comm] using htail



/--
Cancellation-free domination reduction: it is enough to bound the zero-extended
Gaussian tail summand by a constant multiple of the sum of the two norms in
the corresponding Chapter 2 symmetric pair.
-/
theorem jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat) (C : ℝ)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M)) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hmajorant : Summable fun r : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z r :=
    Ch02.summable_jacobiSeriesSymmetricPairNormMajorant q z hq_norm
  have hshift : Summable fun k : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
    exact (summable_nat_add_iff M).mpr hmajorant
  exact jacobiTripleProduct_of_gaussianWeightedTail_dominated q z hq_norm hq hz M
    (fun k => C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M))
    (hshift.mul_left C) h_bound

/--
Jacobi's triple product, proved in Chapter 3 from the finite JTP and the
uniform Gaussian-tail domination package.
-/
theorem jacobiTripleProduct_via_finiteJTP (q z : ℂ) (hq_norm : ‖q‖ < 1) (hz : z ≠ 0) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  by_cases hq : q = 0
  · subst q
    exact Ch02.jacobiTripleProduct_q_zero z
  · rcases exists_gaussianWeightedTailSummand_pairMajorant_bound q z hq_norm 0 with
      ⟨C, _hC_nonneg, hbound⟩
    exact jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant q z hq_norm hq hz 0 C
      hbound





end FiniteJTP

end Ch03

namespace Ch02

/--
Jacobi's triple product identity (Chan Theorem 2.1, Eq. 2.1), proved via the
finite Jacobi triple product and Gaussian-tail domination from Chapter 3.
-/
theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  Ch03.jacobiTripleProduct_via_finiteJTP q z hq hz

end Ch02

end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 4 — Part I: Some applications of Jacobi's triple product

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 4, pp. 21–30.)

This chapter spins off four named identities from the Jacobi triple
product (Theorem 4.1, Euler's pentagonal theorem, Theorem 4.3, the
quintuple product identity).  The Jacobi triple product is now available;
the remaining infinite applications need the specialization and rewriting
layers connecting those products and bilateral sums to Chan's displayed forms.
-/

namespace RNotesQseries
namespace PartI
namespace Ch04

open RNotesQseries.PartI.Ch02 (jacobiInfiniteProduct jacobiInfiniteSeries jacobiTripleProduct)
open RNotesQseries.PartI.Ch03 (finiteJTPRHS finite_jacobi_triple_product)
open Filter

open scoped Topology

section Field

variable {R : Type*} [Field R]





















/- The infinite Theorem 4.1 equality is now reduced to specializing JTP and
rewriting the resulting product and bilateral series into Chan's displayed form. -/

























































/-! ## Mod-5 residue factors for Rogers-Ramanujan (Ch7 dependency)

The classical R-R proof needs:
`(q;q)_∞ = ∏_{k=1..5} (q^k;q^5)_∞`.

Each factor `(q^k;q^5)_∞` = `∏'_n (1 - q^(k + 5n))` for `n ≥ 0`. -/

/-- `(q^k; q^5)_∞` truncated factor: `1 - q^k · q^(5n) = 1 - q^(k + 5n)`. -/
def rrMod5Factor (q : ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  1 - q ^ (k + 5 * n)

@[simp] theorem rrMod5Factor_def (q : ℂ) (k n : ℕ) :
    rrMod5Factor q k n = 1 - q ^ (k + 5 * n) := rfl

/-- For ‖q‖ < 1 and k ≥ 1: `Summable fun n => ‖-q^k · (q^5)^n‖`. -/
private theorem summable_norm_rrMod5_tail (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun n : ℕ => ‖-q ^ k * (q ^ 5) ^ n‖ := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact Ch02.summable_norm_mul_geometric_complex (-(q ^ k)) (q ^ 5) hq5

/-- The k-th mod-5 residue factor family is multipliable for ‖q‖ < 1. -/
theorem multipliable_rrMod5Factor (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Multipliable fun n : ℕ => rrMod5Factor q k n := by
  have h := multipliable_one_add_of_summable (summable_norm_rrMod5_tail q hq k)
  refine h.congr fun n => ?_
  simp only [rrMod5Factor]
  rw [show q ^ (k + 5 * n) = q ^ k * (q ^ 5) ^ n by
    rw [pow_add, pow_mul]]
  ring

/-- Each rrMod5Factor is nonzero for `‖q‖ < 1` and `k ≥ 1`. -/
theorem rrMod5Factor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    rrMod5Factor q k n ≠ 0 := by
  intro hzero
  have h_eq : q ^ (k + 5 * n) = 1 := by
    have : 1 - q ^ (k + 5 * n) = 0 := by simpa [rrMod5Factor] using hzero
    linear_combination -this
  have h_norm_one : ‖q ^ (k + 5 * n)‖ = 1 := by rw [h_eq, norm_one]
  rw [norm_pow] at h_norm_one
  have hq_nn : 0 ≤ ‖q‖ := norm_nonneg _
  have hexp_pos : 0 < k + 5 * n := by omega
  have h_lt : ‖q‖ ^ (k + 5 * n) < 1 :=
    pow_lt_one₀ hq_nn hq hexp_pos.ne'
  linarith

/-! ### Rogers-Ramanujan theta series via JTP at q^5

S₁(q) := ∑'_{j : ℤ} (-1)^j · q^(j(5j+1)/2) — JTP series at Q := Y^5, z := -Y (Y² = q).
S₂(q) := ∑'_{j : ℤ} (-1)^j · q^(j(5j+3)/2) — JTP series at Q := Y^5, z := -Y^3 (Y² = q).
-/

/-- Identity needed for series-side: `2 · (j(5j+1)/2) = j(5j+1)`. -/
private lemma int_two_dvd_j_mul_five_j_add_one (j : Int) : (2 : Int) ∣ j * (5 * j + 1) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (5 * j + 1), by rw [hm]; ring⟩
  · exact ⟨j * (5 * m + 3), by rw [hm]; ring⟩

/-- Identity needed for series-side: `2 · (j(5j+3)/2) = j(5j+3)`. -/
private lemma int_two_dvd_j_mul_five_j_add_three (j : Int) : (2 : Int) ∣ j * (5 * j + 3) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (5 * j + 3), by rw [hm]; ring⟩
  · exact ⟨j * (5 * m + 4), by rw [hm]; ring⟩

/-- For Y² = q and Y ≠ 0: `Y^(j(5j+1)) = q^(j(5j+1)/2)` for all j : ℤ.
This is the key algebraic identity for the JTP series-to-theta translation. -/
private lemma rr_zpow_Y_five_j_plus_one (Y q : ℂ) (hYq : Y ^ 2 = q) (j : Int) :
    Y ^ (j * (5 * j + 1)) = q ^ (j * (5 * j + 1) / 2) := by
  have hdiv : (2 : Int) ∣ j * (5 * j + 1) := int_two_dvd_j_mul_five_j_add_one j
  have hmul : 2 * (j * (5 * j + 1) / 2) = j * (5 * j + 1) := by
    rw [show 2 * (j * (5 * j + 1) / 2) = (j * (5 * j + 1) / 2) * 2 by ring]
    exact Int.ediv_mul_cancel hdiv
  calc
    Y ^ (j * (5 * j + 1)) = Y ^ (2 * (j * (5 * j + 1) / 2)) := by rw [hmul]
    _ = (Y ^ (2 : Int)) ^ (j * (5 * j + 1) / 2) := by rw [zpow_mul]
    _ = (Y ^ 2) ^ (j * (5 * j + 1) / 2) := by rfl
    _ = q ^ (j * (5 * j + 1) / 2) := by rw [hYq]

/-- Analogous identity for `5j + 3`. -/
private lemma rr_zpow_Y_five_j_plus_three (Y q : ℂ) (hYq : Y ^ 2 = q) (j : Int) :
    Y ^ (j * (5 * j + 3)) = q ^ (j * (5 * j + 3) / 2) := by
  have hdiv : (2 : Int) ∣ j * (5 * j + 3) := int_two_dvd_j_mul_five_j_add_three j
  have hmul : 2 * (j * (5 * j + 3) / 2) = j * (5 * j + 3) := by
    rw [show 2 * (j * (5 * j + 3) / 2) = (j * (5 * j + 3) / 2) * 2 by ring]
    exact Int.ediv_mul_cancel hdiv
  calc
    Y ^ (j * (5 * j + 3)) = Y ^ (2 * (j * (5 * j + 3) / 2)) := by rw [hmul]
    _ = (Y ^ (2 : Int)) ^ (j * (5 * j + 3) / 2) := by rw [zpow_mul]
    _ = (Y ^ 2) ^ (j * (5 * j + 3) / 2) := by rfl
    _ = q ^ (j * (5 * j + 3) / 2) := by rw [hYq]

/-- The first theta series equals jacobiInfiniteSeries at (Y^5, -Y). -/
theorem theta_sum_1_eq_jacobiSeries (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) :
    (Ch02.jacobiInfiniteSeries (Y ^ 5) (-Y) : ℂ) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2) := by
  rw [Ch02.jacobiInfiniteSeries]
  refine tsum_congr fun j => ?_
  -- Term: (-Y)^j · (Y^5)^(j²) = (-1)^j · Y^j · Y^(5j²) = (-1)^j · Y^(j + 5j²) = (-1)^j · q^(j(5j+1)/2).
  have h1 : (-Y : ℂ) ^ j = (-1) ^ j * Y ^ j := by
    rw [show (-Y : ℂ) = (-1 : ℂ) * Y from by ring]
    rw [mul_zpow]
  have h2 : ((Y : ℂ) ^ 5) ^ (j ^ 2) = Y ^ (5 * (j * j)) := by
    rw [show j ^ 2 = j * j from by ring]
    rw [show ((Y : ℂ) ^ 5) ^ (j * j) = (Y ^ (5 : ℤ)) ^ (j * j) from rfl]
    rw [← zpow_mul]
  rw [h1, h2]
  have h_mul : Y ^ j * Y ^ (5 * (j * j)) = Y ^ (j + 5 * (j * j)) := by
    rw [← zpow_add₀ hYne]
  have h_exp : (j + 5 * (j * j) : ℤ) = j * (5 * j + 1) := by ring
  rw [show ((-1 : ℂ) ^ j * Y ^ j) * Y ^ (5 * (j * j)) =
          (-1) ^ j * (Y ^ j * Y ^ (5 * (j * j))) from by ring]
  rw [h_mul, h_exp]
  rw [rr_zpow_Y_five_j_plus_one Y q hYq j]

/-- The second theta series equals jacobiInfiniteSeries at (Y^5, -Y^3). -/
theorem theta_sum_2_eq_jacobiSeries (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) :
    (Ch02.jacobiInfiniteSeries (Y ^ 5) (-Y ^ 3) : ℂ) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2) := by
  rw [Ch02.jacobiInfiniteSeries]
  refine tsum_congr fun j => ?_
  have h1 : (-(Y ^ 3) : ℂ) ^ j = (-1) ^ j * (Y ^ 3) ^ j := by
    rw [show (-(Y ^ 3) : ℂ) = (-1 : ℂ) * Y ^ 3 from by ring]
    rw [mul_zpow]
  have h_Y3 : ((Y : ℂ) ^ 3) ^ j = Y ^ (3 * j) := by
    rw [show ((Y : ℂ) ^ 3 : ℂ) = Y ^ (3 : ℤ) from rfl]
    rw [← zpow_mul]
  have h2 : ((Y : ℂ) ^ 5) ^ (j ^ 2) = Y ^ (5 * (j * j)) := by
    rw [show j ^ 2 = j * j from by ring]
    rw [show ((Y : ℂ) ^ 5) ^ (j * j) = (Y ^ (5 : ℤ)) ^ (j * j) from rfl]
    rw [← zpow_mul]
  rw [h1, h_Y3, h2]
  rw [show ((-1 : ℂ) ^ j * Y ^ (3 * j)) * Y ^ (5 * (j * j)) =
          (-1) ^ j * (Y ^ (3 * j) * Y ^ (5 * (j * j))) from by ring]
  rw [← zpow_add₀ hYne]
  have h_exp : (3 * j + 5 * (j * j) : ℤ) = j * (5 * j + 3) := by ring
  rw [h_exp, rr_zpow_Y_five_j_plus_three Y q hYq j]

/-- For Y² = q: `(Y^5)^(2m) = q^(5m)`. -/
private lemma Y_pow_five_even (Y q : ℂ) (hYq : Y ^ 2 = q) (m : ℕ) :
    (Y ^ 5) ^ (2 * m) = q ^ (5 * m) := by
  rw [← pow_mul, show 5 * (2 * m) = 2 * (5 * m) from by ring, pow_mul, hYq]

/-- jacobiProductNatFactor at (Y^5, -Y) equals the mod-5 triple (k=5,3,2). -/
private theorem jacobiProductNatFactor_S1_substitution
    (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) (n : ℕ) :
    Ch02.jacobiProductNatFactor (Y ^ 5) (-Y) n =
      rrMod5Factor q 5 n * rrMod5Factor q 3 n * rrMod5Factor q 2 n := by
  have hEven : (Y ^ 5) ^ (2 * (n + 1)) = q ^ (5 + 5 * n) := by
    rw [show 2 * (n + 1) = 2 * (n + 1) from rfl, Y_pow_five_even Y q hYq (n + 1)]
    congr 1; ring
  have hOddBase : (Y ^ 5) ^ (2 * (n + 1) - 1) = Y * q ^ (5 * n + 2) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 from by omega]
    rw [pow_succ, Y_pow_five_even Y q hYq n]
    have hY5 : (Y : ℂ) ^ 5 = Y * (Y ^ 2) ^ 2 := by ring
    rw [hY5, hYq]
    rw [show q ^ (5 * n + 2) = q ^ (5 * n) * q ^ 2 from by rw [← pow_add]]
    ring
  simp only [Ch02.jacobiProductNatFactor, Ch02.jacobiProductEvenFactor,
    Ch02.jacobiProductOddFactor, rrMod5Factor]
  rw [hEven, hOddBase]
  have h_inv : (-Y : ℂ)⁻¹ = -Y⁻¹ := by rw [neg_inv]
  rw [h_inv]
  have h_term2 : -Y * (Y * q ^ (5 * n + 2)) = -q ^ (5 * n + 3) := by
    have hYY : Y * Y = q := by rw [← sq, hYq]
    have h_succ : q ^ (5 * n + 3) = q * q ^ (5 * n + 2) := by
      rw [show 5 * n + 3 = 1 + (5 * n + 2) from by omega, pow_add, pow_one]
    rw [show -Y * (Y * q ^ (5 * n + 2)) = -(Y * Y) * q ^ (5 * n + 2) from by ring]
    rw [hYY, h_succ]; ring
  have h_term3 : -Y⁻¹ * (Y * q ^ (5 * n + 2)) = -q ^ (5 * n + 2) := by
    field_simp
  rw [h_term2, h_term3]
  -- Goal: (1 - q^(5+5n)) * (1 + -q^(5n+3)) * (1 + -q^(5n+2))
  --       = (1 - q^(5+5n)) * (1 - q^(3+5n)) * (1 - q^(2+5n))
  rw [show (5 * n + 3 : ℕ) = 3 + 5 * n from by omega,
      show (5 * n + 2 : ℕ) = 2 + 5 * n from by omega]
  ring

/-- For Y² = q with ‖q‖ < 1: ‖Y^5‖ < 1. -/
private lemma norm_Y_pow_5_lt_one (Y q : ℂ) (hYq : Y ^ 2 = q) (hq : ‖q‖ < 1) :
    ‖Y ^ 5‖ < 1 := by
  have hY_sq : ‖Y‖ ^ 2 = ‖q‖ := by
    rw [← norm_pow, hYq]
  have hY_nn : 0 ≤ ‖Y‖ := norm_nonneg _
  have hY_lt : ‖Y‖ < 1 := by
    have h := hq
    rw [← hY_sq] at h
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by simpa using h)
  rw [norm_pow]
  exact pow_lt_one₀ hY_nn hY_lt (by norm_num)

/-- The JTP product at (Y^5, -Y) decomposes into the mod-5 triple. -/
theorem jacobiInfiniteProduct_S1_eq_mod5_triple
    (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) (hq : ‖q‖ < 1) :
    Ch02.jacobiInfiniteProduct (Y ^ 5) (-Y) =
      (∏' n : ℕ, rrMod5Factor q 5 n) * (∏' n : ℕ, rrMod5Factor q 3 n) *
      (∏' n : ℕ, rrMod5Factor q 2 n) := by
  have hY5norm : ‖Y ^ 5‖ < 1 := norm_Y_pow_5_lt_one Y q hYq hq
  -- HasProd for each factor.
  have hP5 := (multipliable_rrMod5Factor q hq 5).hasProd
  have hP3 := (multipliable_rrMod5Factor q hq 3).hasProd
  have hP2 := (multipliable_rrMod5Factor q hq 2).hasProd
  -- Triple HasProd via .mul.
  have hP_triple : HasProd
      (fun n : ℕ => rrMod5Factor q 5 n * rrMod5Factor q 3 n * rrMod5Factor q 2 n)
      ((∏' n, rrMod5Factor q 5 n) * (∏' n, rrMod5Factor q 3 n) *
       (∏' n, rrMod5Factor q 2 n)) :=
    (hP5.mul hP3).mul hP2
  -- Connect to jacobiProductNatFactor via the term-level identification.
  have hP_eq : HasProd (fun n : ℕ => Ch02.jacobiProductNatFactor (Y ^ 5) (-Y) n)
      ((∏' n, rrMod5Factor q 5 n) * (∏' n, rrMod5Factor q 3 n) *
       (∏' n, rrMod5Factor q 2 n)) := by
    refine hP_triple.congr_fun fun n => ?_
    exact jacobiProductNatFactor_S1_substitution q Y hYne hYq n
  rw [Ch02.jacobiInfiniteProduct_eq_tprod_natFactor]
  exact hP_eq.tprod_eq

/-- Term-level identification for S₂: jacobiProductNatFactor (Y^5) (-Y^3) =
mod-5 triple-factor for residues k=5,4,1. -/
private theorem jacobiProductNatFactor_S2_substitution
    (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) (n : ℕ) :
    Ch02.jacobiProductNatFactor (Y ^ 5) (-Y ^ 3) n =
      rrMod5Factor q 5 n * rrMod5Factor q 4 n * rrMod5Factor q 1 n := by
  have hEven : (Y ^ 5) ^ (2 * (n + 1)) = q ^ (5 + 5 * n) := by
    rw [Y_pow_five_even Y q hYq (n + 1)]
    congr 1; ring
  have hOddBase : (Y ^ 5) ^ (2 * (n + 1) - 1) = Y * q ^ (5 * n + 2) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 from by omega]
    rw [pow_succ, Y_pow_five_even Y q hYq n]
    have hY5 : (Y : ℂ) ^ 5 = Y * (Y ^ 2) ^ 2 := by ring
    rw [hY5, hYq]
    rw [show q ^ (5 * n + 2) = q ^ (5 * n) * q ^ 2 from by rw [← pow_add]]
    ring
  simp only [Ch02.jacobiProductNatFactor, Ch02.jacobiProductEvenFactor,
    Ch02.jacobiProductOddFactor, rrMod5Factor]
  rw [hEven, hOddBase]
  -- 2nd factor: 1 + -Y³ · (Y · q^(5n+2)) = 1 - Y^4 · q^(5n+2) = 1 - q^(5n+4)
  have hY4 : (Y : ℂ) ^ 4 = q ^ 2 := by
    rw [show (Y : ℂ) ^ 4 = (Y ^ 2) ^ 2 from by ring, hYq]
  have h_term2 : -Y ^ 3 * (Y * q ^ (5 * n + 2)) = -q ^ (5 * n + 4) := by
    have : -Y ^ 3 * (Y * q ^ (5 * n + 2)) = -(Y ^ 4) * q ^ (5 * n + 2) := by ring
    rw [this, hY4]
    rw [show q ^ (5 * n + 4) = q ^ 2 * q ^ (5 * n + 2) from by
      rw [← pow_add]; congr 1; omega]
    ring
  -- 3rd factor: 1 + (-Y^3)⁻¹ · (Y · q^(5n+2)) = 1 - Y^(-2) · q^(5n+2) = 1 - q^(-1) · q^(5n+2) = 1 - q^(5n+1)
  have h_term3 : (-(Y ^ 3) : ℂ)⁻¹ * (Y * q ^ (5 * n + 2)) = -q ^ (5 * n + 1) := by
    have hY_ne : (Y : ℂ) ≠ 0 := hYne
    have h_inv_Y3 : (-(Y ^ 3) : ℂ)⁻¹ = -(Y ^ 3)⁻¹ := by rw [neg_inv]
    rw [h_inv_Y3]
    have hq_ne_zero : q ≠ 0 := by
      intro hq_eq
      apply hYne
      have : Y ^ 2 = 0 := hq_eq ▸ hYq
      exact pow_eq_zero_iff (n := 2) (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
    have h_step : -(Y ^ 3)⁻¹ * (Y * q ^ (5 * n + 2)) = -((Y ^ 2)⁻¹ * q ^ (5 * n + 2)) := by
      field_simp
    rw [h_step, hYq]
    rw [show q ^ (5 * n + 2) = q * q ^ (5 * n + 1) from by
      rw [show 5 * n + 2 = (5 * n + 1) + 1 from by omega, pow_succ]; ring]
    field_simp
  rw [h_term2, h_term3]
  rw [show (5 * n + 4 : ℕ) = 4 + 5 * n from by omega,
      show (5 * n + 1 : ℕ) = 1 + 5 * n from by omega]
  ring

/-- The JTP product at (Y^5, -Y^3) decomposes into the S₂ mod-5 triple. -/
theorem jacobiInfiniteProduct_S2_eq_mod5_triple
    (q Y : ℂ) (hYne : Y ≠ 0) (hYq : Y ^ 2 = q) (hq : ‖q‖ < 1) :
    Ch02.jacobiInfiniteProduct (Y ^ 5) (-Y ^ 3) =
      (∏' n : ℕ, rrMod5Factor q 5 n) * (∏' n : ℕ, rrMod5Factor q 4 n) *
      (∏' n : ℕ, rrMod5Factor q 1 n) := by
  have hP5 := (multipliable_rrMod5Factor q hq 5).hasProd
  have hP4 := (multipliable_rrMod5Factor q hq 4).hasProd
  have hP1 := (multipliable_rrMod5Factor q hq 1).hasProd
  have hP_triple : HasProd
      (fun n : ℕ => rrMod5Factor q 5 n * rrMod5Factor q 4 n * rrMod5Factor q 1 n)
      ((∏' n, rrMod5Factor q 5 n) * (∏' n, rrMod5Factor q 4 n) *
       (∏' n, rrMod5Factor q 1 n)) :=
    (hP5.mul hP4).mul hP1
  have hP_eq : HasProd (fun n : ℕ => Ch02.jacobiProductNatFactor (Y ^ 5) (-Y ^ 3) n)
      ((∏' n, rrMod5Factor q 5 n) * (∏' n, rrMod5Factor q 4 n) *
       (∏' n, rrMod5Factor q 1 n)) := by
    refine hP_triple.congr_fun fun n => ?_
    exact jacobiProductNatFactor_S2_substitution q Y hYne hYq n
  rw [Ch02.jacobiInfiniteProduct_eq_tprod_natFactor]
  exact hP_eq.tprod_eq

/-- **Theorem**: theta sum S₂ via mod-5 product. -/
theorem theta_sum_2_eq_mod5_product (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2)) =
      (∏' n : ℕ, rrMod5Factor q 5 n) * (∏' n : ℕ, rrMod5Factor q 4 n) *
      (∏' n : ℕ, rrMod5Factor q 1 n) := by
  obtain ⟨Y, hYq⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by norm_num)
  have hYne : Y ≠ 0 := by
    intro hY_zero
    apply hq_ne
    rw [← hYq, hY_zero]; ring
  have hY5_norm : ‖Y ^ 5‖ < 1 := norm_Y_pow_5_lt_one Y q hYq hq
  have hnegY3_ne : (-(Y ^ 3) : ℂ) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    exact pow_ne_zero 3 hYne
  rw [← theta_sum_2_eq_jacobiSeries q Y hYne hYq]
  rw [← Ch02.jacobiTripleProduct (Y ^ 5) (-Y ^ 3) hY5_norm hnegY3_ne]
  exact jacobiInfiniteProduct_S2_eq_mod5_triple q Y hYne hYq hq

/-- **Theorem**: theta sum S₁ via mod-5 product (the key Step 2 result for R-R).
For `‖q‖ < 1, q ≠ 0`:
`∑'_j (-1)^j · q^(j(5j+1)/2) = ∏' (q^5;q^5)·(q^3;q^5)·(q^2;q^5) factors`. -/
theorem theta_sum_1_eq_mod5_product (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2)) =
      (∏' n : ℕ, rrMod5Factor q 5 n) * (∏' n : ℕ, rrMod5Factor q 3 n) *
      (∏' n : ℕ, rrMod5Factor q 2 n) := by
  obtain ⟨Y, hYq⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by norm_num)
  have hYne : Y ≠ 0 := by
    intro hY_zero
    apply hq_ne
    rw [← hYq, hY_zero]; ring
  have hY5_norm : ‖Y ^ 5‖ < 1 := norm_Y_pow_5_lt_one Y q hYq hq
  have hnegY_ne : (-Y : ℂ) ≠ 0 := neg_ne_zero.mpr hYne
  -- Combine: theta sum = jacobiInfiniteSeries = jacobiInfiniteProduct = mod-5 triple.
  rw [← theta_sum_1_eq_jacobiSeries q Y hYne hYq]
  rw [← Ch02.jacobiTripleProduct (Y ^ 5) (-Y) hY5_norm hnegY_ne]
  exact jacobiInfiniteProduct_S1_eq_mod5_triple q Y hYne hYq hq

/-- The infinite product of the k-th mod-5 residue factor is nonzero for `‖q‖ < 1`, `k ≥ 1`. -/
theorem tprod_rrMod5Factor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    (∏' n : ℕ, rrMod5Factor q k n) ≠ 0 := by
  have h_eq_form : (∏' n : ℕ, rrMod5Factor q k n) =
      ∏' n : ℕ, (1 + -(q ^ k * (q ^ 5) ^ n)) := by
    refine tprod_congr fun n => ?_
    simp only [rrMod5Factor]
    rw [show q ^ (k + 5 * n) = q ^ k * (q ^ 5) ^ n by rw [pow_add, pow_mul]]
    ring
  rw [h_eq_form]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(q ^ k * (q ^ 5) ^ n)) ?_ ?_
  · intro n
    have h_ne := rrMod5Factor_ne_zero q hq k hk n
    have h_eq : (1 + -(q ^ k * (q ^ 5) ^ n) : ℂ) = rrMod5Factor q k n := by
      simp only [rrMod5Factor]
      rw [show q ^ (k + 5 * n) = q ^ k * (q ^ 5) ^ n by rw [pow_add, pow_mul]]
      ring
    rw [h_eq]
    exact h_ne
  · have h := summable_norm_rrMod5_tail q hq k
    refine h.congr fun n => ?_
    simp [norm_neg, norm_mul]

/-- Finite identity: `(q;q)_{5N} = ∏_{n<N} (1-q^(5n+1))(1-q^(5n+2))(1-q^(5n+3))(1-q^(5n+4))(1-q^(5n+5))`. -/
private theorem mod5_product_partial_eq (q : ℂ) (N : ℕ) :
    qPochhammer q (5 * N) =
      ∏ n ∈ Finset.range N,
        ((1 - q ^ (5 * n + 1)) * (1 - q ^ (5 * n + 2)) *
         (1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 4)) *
         (1 - q ^ (5 * n + 5))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h5 : 5 * (N + 1) = 5 * N + 5 := by ring
    rw [h5]
    -- Decompose qPochhammer q (5*N + 5) = qPochhammer q (5*N) * 5 factors.
    have h_unfold :
        qPochhammer q (5 * N + 5) =
          qPochhammer q (5 * N) *
          (1 - q ^ (5 * N + 1)) * (1 - q ^ (5 * N + 2)) *
          (1 - q ^ (5 * N + 3)) * (1 - q ^ (5 * N + 4)) *
          (1 - q ^ (5 * N + 5)) := by
      have e1 : 5 * N + 1 = (5 * N) + 1 := rfl
      have e2 : 5 * N + 2 = ((5 * N) + 1) + 1 := by omega
      have e3 : 5 * N + 3 = (((5 * N) + 1) + 1) + 1 := by omega
      have e4 : 5 * N + 4 = ((((5 * N) + 1) + 1) + 1) + 1 := by omega
      have e5 : 5 * N + 5 = (((((5 * N) + 1) + 1) + 1) + 1) + 1 := by omega
      rw [e5, qPochhammer_succ, ← e4]
      rw [show (5 * N + 4 : ℕ) = ((5 * N + 3) + 1 : ℕ) from by omega, qPochhammer_succ]
      rw [show (5 * N + 3 : ℕ) = ((5 * N + 2) + 1 : ℕ) from by omega, qPochhammer_succ]
      rw [show (5 * N + 2 : ℕ) = ((5 * N + 1) + 1 : ℕ) from by omega, qPochhammer_succ]
      rw [show (5 * N + 1 : ℕ) = ((5 * N) + 1 : ℕ) from rfl, qPochhammer_succ]
    rw [h_unfold]
    ring

/-- Nat-indexed Euler product factor `1 - q^(n+1)`. -/
def eulerPentagonalProductFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (n + 1)

/-- Euler's infinite product side, Nat-indexed from exponent `1`. -/
noncomputable def eulerPentagonalInfiniteProduct (q : ℂ) : ℂ :=
  ∏' n : ℕ, eulerPentagonalProductFactor q n

private theorem summable_norm_eulerPentagonalProduct_tail (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖-q ^ (n + 1)‖ := by
  have h := Ch02.summable_norm_mul_geometric_complex (-q) q hq
  refine h.congr fun n => ?_
  congr 1
  rw [show -q * q ^ n = -q ^ (n + 1) by
    rw [pow_succ']
    ring]

/-- The Nat-indexed Euler product is multipliable for `‖q‖ < 1`. -/
theorem multipliable_eulerPentagonalProductFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => eulerPentagonalProductFactor q n := by
  have h := multipliable_one_add_of_summable (summable_norm_eulerPentagonalProduct_tail q hq)
  simpa [eulerPentagonalProductFactor, sub_eq_add_neg] using h



/-- Finite partial products of the Nat-indexed Euler product are q-Pochhammer symbols. -/
theorem eulerPentagonalProductFactor_partial_eq_qPochhammer (q : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, eulerPentagonalProductFactor q n) = qPochhammer q N := by
  induction N with
  | zero =>
      simp [eulerPentagonalProductFactor]
  | succ N ih =>
      rw [Finset.prod_range_succ, ih, qPochhammer_succ]
      simp [eulerPentagonalProductFactor]

/-- The finite q-Pochhammer products tend to Euler's infinite product. -/
theorem tendsto_eulerPentagonalProductTrunc (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammer q N) atTop
      (𝓝 (eulerPentagonalInfiniteProduct q)) := by
  have h := (multipliable_eulerPentagonalProductFactor q hq).tendsto_prod_tprod_nat
  simpa [eulerPentagonalInfiniteProduct,
    eulerPentagonalProductFactor_partial_eq_qPochhammer] using h

/-- The partial qPochhammer at `5N` converges to `(q;q)_∞`. -/
theorem tendsto_qPochhammer_5N (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammer q (5 * N)) atTop
      (𝓝 (eulerPentagonalInfiniteProduct q)) := by
  have h_main := tendsto_eulerPentagonalProductTrunc q hq
  have h_5N : Tendsto (fun N : ℕ => 5 * N) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_id
    show N ≤ 5 * N
    omega
  exact h_main.comp h_5N



/-- Euler's infinite product equals the mod-5 regrouped product. -/
theorem eulerPentagonalInfiniteProduct_eq_mod5_regroup (q : ℂ) (hq : ‖q‖ < 1) :
    eulerPentagonalInfiniteProduct q =
      (∏' n : ℕ, rrMod5Factor q 1 n) * (∏' n : ℕ, rrMod5Factor q 2 n) *
      (∏' n : ℕ, rrMod5Factor q 3 n) * (∏' n : ℕ, rrMod5Factor q 4 n) *
      (∏' n : ℕ, rrMod5Factor q 5 n) := by
  have hLHS_tendsto := tendsto_qPochhammer_5N q hq
  have hRHS_tendsto :
      Tendsto (fun N : ℕ =>
        (∏ n ∈ Finset.range N, rrMod5Factor q 1 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 2 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 3 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 4 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 5 n))
        atTop
        (𝓝 ((∏' n, rrMod5Factor q 1 n) * (∏' n, rrMod5Factor q 2 n) *
            (∏' n, rrMod5Factor q 3 n) * (∏' n, rrMod5Factor q 4 n) *
            (∏' n, rrMod5Factor q 5 n))) :=
    (((((multipliable_rrMod5Factor q hq 1).tendsto_prod_tprod_nat.mul
        (multipliable_rrMod5Factor q hq 2).tendsto_prod_tprod_nat).mul
        (multipliable_rrMod5Factor q hq 3).tendsto_prod_tprod_nat).mul
        (multipliable_rrMod5Factor q hq 4).tendsto_prod_tprod_nat).mul
        (multipliable_rrMod5Factor q hq 5).tendsto_prod_tprod_nat)
  -- Bridge the two Tendsto's: the partial qPochhammer equals the 5-separate prods.
  have h_partial_eq : ∀ N : ℕ,
      qPochhammer q (5 * N) =
        (∏ n ∈ Finset.range N, rrMod5Factor q 1 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 2 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 3 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 4 n) *
        (∏ n ∈ Finset.range N, rrMod5Factor q 5 n) := by
    intro N
    rw [mod5_product_partial_eq q N]
    -- Now goal: ∏ n, (5-factor product) = ∏ ... rrMod5 1 · ∏ ... rrMod5 2 · ... · ∏ ... rrMod5 5
    have h_factor_eq : ∀ n : ℕ,
        (1 - q ^ (5 * n + 1)) * (1 - q ^ (5 * n + 2)) *
        (1 - q ^ (5 * n + 3)) * (1 - q ^ (5 * n + 4)) *
        (1 - q ^ (5 * n + 5)) =
        rrMod5Factor q 1 n * rrMod5Factor q 2 n *
        rrMod5Factor q 3 n * rrMod5Factor q 4 n *
        rrMod5Factor q 5 n := by
      intro n
      simp only [rrMod5Factor]
      ring
    rw [Finset.prod_congr rfl (fun n _ => h_factor_eq n)]
    simp only [Finset.prod_mul_distrib]
  have hRHS_alt :
      Tendsto (fun N : ℕ => qPochhammer q (5 * N)) atTop
        (𝓝 ((∏' n, rrMod5Factor q 1 n) * (∏' n, rrMod5Factor q 2 n) *
            (∏' n, rrMod5Factor q 3 n) * (∏' n, rrMod5Factor q 4 n) *
            (∏' n, rrMod5Factor q 5 n))) := by
    refine hRHS_tendsto.congr' ?_
    refine Filter.Eventually.of_forall fun N => ?_
    exact (h_partial_eq N).symm
  exact tendsto_nhds_unique hLHS_tendsto hRHS_alt

/-- `(q;q)_∞ ≠ 0` for `‖q‖ < 1` (via the mod-5 regrouping, each factor nonzero). -/
theorem eulerPentagonalInfiniteProduct_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    eulerPentagonalInfiniteProduct q ≠ 0 := by
  rw [eulerPentagonalInfiniteProduct_eq_mod5_regroup q hq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · exact tprod_rrMod5Factor_ne_zero q hq 1 (by norm_num)
  · exact tprod_rrMod5Factor_ne_zero q hq 2 (by norm_num)
  · exact tprod_rrMod5Factor_ne_zero q hq 3 (by norm_num)
  · exact tprod_rrMod5Factor_ne_zero q hq 4 (by norm_num)
  · exact tprod_rrMod5Factor_ne_zero q hq 5 (by norm_num)




















































































































/- The infinite Euler pentagonal theorem is proved above as
`eulerPentagonalInfiniteProduct_eq_tsum`. -/







/- The infinite Theorem 4.3 identity is deferred until its JTP specialization
and rewriting layer is formalized. -/



























































































































































































































































































































































































































































/- The infinite quintuple product identity is deferred to the JTP specialization
and rewriting layer used in Chan's proof. -/

/-! ### Finite JTP specialized at z = 1: Euler pentagonal general identity -/

















end Field

/-! ### Quintuple product identity: final assembly via Tannery-style convergence

The strategy: prove both the LHS product truncation and the qPoch⁶×combinedMonomialSum
converge to `quintupleProductLHS`, then their difference → 0, closing the identity.

Key bridge: a generic "fixed-core + uniform-tail" convergence lemma. -/

section QuintupleAssembly

open scoped Topology
open Filter





/-! ### Quintuple product: uniform tail estimate for the combined monomial sum -/













/-! Dead Route B end-cap removed: the bridge to `quintupleProductRHS` is now
done entirely via Route A (JTP product decomposition) below. The upstream
`qPoch_qsix_mul_quintupleCombinedMonomial*` and `tendsto_qPoch_mul_quintupleFiniteJTPCombinedMonomial*`
infrastructure is retained in case it's useful for future routes. -/

/-! #### Route A: Product decomposition via JTP

The quintuple product factors decompose as:
  quintupleProductFactor(n) = JacobiNatFactor(q, -z, n) × JacobiNatFactor(q², -z²/q², n) / (1-q^{4n+4})

At the infinite product level:
  quintupleProductLHS = jacobiInfiniteProduct(q, -z) × jacobiInfiniteProduct(q², -z²/q²) / (q⁴;q⁴)_∞

Then JTP converts each infinite product to a bilateral series, and the product
of two series (after mod-3 regrouping) gives ExplicitRHS. -/

























-- Remove old final assembly that needed hqPoch_ne
-- (no longer needed since we use the finite identity route)

end QuintupleAssembly

/- Theorem 4.3 (Jacobi's identity) lives in `Chapter04_T43.lean`. -/

end Ch04
end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Part II: Rogers-Ramanujan: first proof (functional equation)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 7, pp. 47-52.)

Stub: definitions and theorem statements to be filled in as we work
through the chapter.
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Field

variable {R : Type*} [Field R]






























































































/-! ### Theorem 7.3 — The a-deformed Rogers-Ramanujan identity (Chan Eq. 7.4)

The exponent `λ(r) = r(5r+1)/2` (Chan Eq. 7.5) and the function
`C_r(a) = 1 / ((q)_1 (q)_2 ⋯ (q)_r (aq^r)(aq^{r+1})⋯)`
(Chan Eq. 7.6). Theorem 7.3 states:
  `∑_{n≥0} q^{n²+(1-m)n} a^n / (q)_n
     = ∑_{r≥0} (-1)^r a^{2r} q^{λ(r)-mr} (1 - a^m q^{2mr}) C_r(a)`.
Setting `m = 2, a = q` recovers the first Rogers-Ramanujan identity. -/


















/-! ### Rogers-Ramanujan functional equation (Chan §7.1)

The generalized Rogers-Ramanujan function is
`J(x, q, N) = ∑_{n=0}^N x^n q^{n²} / (q;q)_n`.

The key functional equation is  `J(x) - J(xq) = xq · J(xq², N-1)`,
which holds termwise because `x^n q^{n²} (1 - q^n) / (q;q)_n`
telescopes via `(1 - q^n) / (q;q)_n = 1 / (q;q)_{n-1}`. -/





























/-! The finite functional equation:
`rrJ x q (N+1) - rrJ (x*q) q (N+1) = x*q * rrJ (x*q²) q N`

under appropriate nonvanishing of `(q;q)_n` for `n ≤ N+1`. -/







/-! #### General functional equation by induction

The finite functional equation `J(x, N+1) - J(xq, N+1) = xq · J(xq², N)`
holds for all `N` under nonvanishing of `(q;q)_m` for `m ≤ N+1`. -/









end Field

/-! ### Infinite Rogers-Ramanujan series: convergence infrastructure

For complex `q` with `‖q‖ < 1`, the finite q-Pochhammer `(q;q)_n` is nonzero,
and the terms `x^n q^{n²} / (q;q)_n` decay super-exponentially. -/

section Complex

open scoped Topology
open Filter

/-- Each factor `(1 - q^{k+1})` is nonzero when `‖q‖ < 1`. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 : ℂ) - q ^ (k + 1) ≠ 0 := by
  have hne : q ^ (k + 1) ≠ 1 := by
    intro heq
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [heq]; simp
    rw [norm_pow] at h1
    have h2 : ‖q‖ ^ (k + 1) < 1 := by
      calc ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ 1 := by
            apply pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          _ < 1 := by simpa using hq
    linarith
  exact sub_ne_zero.mpr (Ne.symm hne)

/-- The finite q-Pochhammer symbol `(q;q)_n` is nonzero when `‖q‖ < 1`. -/
theorem qPochhammer_ne_zero_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q n ≠ 0 := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ]
    exact mul_ne_zero ih (one_sub_pow_ne_zero_of_norm_lt_one q hq n)

















/-- The `n`-th term of J(x,q): `x^n * q^{n²} / (q;q)_n`. -/
noncomputable def rrJTerm (x q : ℂ) (n : ℕ) : ℂ :=
  x ^ n * q ^ (n * n) / qPochhammer q n



/-- The infinite Rogers-Ramanujan series `J(x, q) = ∑_{n≥0} x^n q^{n²} / (q;q)_n`. -/
noncomputable def rrJInf (x q : ℂ) : ℂ := ∑' n, rrJTerm x q n

/-- `rrJTerm` agrees with the summand in the finite `rrJ`. -/
theorem rrJTerm_eq (x q : ℂ) (n : ℕ) :
    rrJTerm x q n = x ^ n * q ^ (n * n) / qPochhammer q n := rfl





























































/-! ## Rogers-Ramanujan first identity — Step 4 (conditional on Step 1 reduction)

Given the **Step 1** sum-to-theta reduction (proved separately via Schur+Tannery),
we can derive the R-R first/second product form. This conditional theorem makes
the dependency explicit. -/

/-- R-R first identity given Step 1: `rrJInf 1 q · (q;q)_∞ = ∑'_j (-1)^j q^(j(5j+1)/2)`. -/
theorem rogersRamanujan_first_given_step1
    (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0)
    (h_step1 :
      rrJInf 1 q * PartI.Ch04.eulerPentagonalInfiniteProduct q =
        ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2)) :
    rrJInf 1 q * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 1 n) *
      (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 4 n) = 1 := by
  -- LHS goal · (∏'·2)·(∏'·3)·(∏'·5) = rrJInf 1 q · (q;q)_∞ = ∑'_j ... = (∏'·5)·(∏'·3)·(∏'·2).
  -- Combined: rrJInf 1 q · (∏'·1)·(∏'·4) = 1.
  have h_step2 := PartI.Ch04.theta_sum_1_eq_mod5_product q hq hq_ne
  have h_step3 := PartI.Ch04.eulerPentagonalInfiniteProduct_eq_mod5_regroup q hq
  have h_ne5 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 5 (by norm_num)
  have h_ne3 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 3 (by norm_num)
  have h_ne2 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 2 (by norm_num)
  -- Substitute everything; multiply both sides by (∏'·2)·(∏'·3)·(∏'·5).
  have h_combined :
      rrJInf 1 q *
        ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) := by
    rw [show
        rrJInf 1 q *
          ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
        (rrJInf 1 q * PartI.Ch04.eulerPentagonalInfiniteProduct q) by
      rw [h_step3]]
    rw [h_step1, h_step2]
  -- From h_combined, cancel (∏'·2)·(∏'·3)·(∏'·5) on both sides.
  have h_factor :
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero h_ne2 h_ne3) h_ne5
  have h_simplified :
      rrJInf 1 q * (∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
        (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
      ((∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) := by
    have := h_combined
    linear_combination this
  -- Cancel the nonzero factor.
  have := mul_right_cancel₀ h_factor (h_simplified.trans (one_mul _).symm)
  exact this

end Complex

end Ch07
end PartII
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Rogers-Ramanujan Step 1 (Schur finite identity + Tannery)

Isolated module for the deepest R-R step: the Schur polynomial recurrence,
its identification with the finite Gaussian sum, and the Tannery limit
yielding `rrJInf 1 q · (q;q)_∞ = ∑'_j (-1)^j q^(j(5j+1)/2)`.

See `docs/RR_step1_schur.md`.
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Complex

open Filter Topology

/-- The Rogers-Ramanujan / Schur polynomial `d_N`, defined by the recurrence
`d_N = d_{N-1} + q^(N-1)·d_{N-2}`, `d_0 = d_1 = 1`. -/
noncomputable def rrPoly (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | (N + 2) => rrPoly q (N + 1) + q ^ (N + 1) * rrPoly q N

@[simp] theorem rrPoly_zero (q : ℂ) : rrPoly q 0 = 1 := rfl
@[simp] theorem rrPoly_one (q : ℂ) : rrPoly q 1 = 1 := rfl

/-- The defining recurrence (wrapper for `N + 2`). -/
theorem rrPoly_succ_succ (q : ℂ) (N : ℕ) :
    rrPoly q (N + 2) = rrPoly q (N + 1) + q ^ (N + 1) * rrPoly q N := rfl







/-- The Schur finite sum `S q N := ∑_{n=0}^{N} q^(n²)·[N-n choose n]_q`. -/
noncomputable def schurSum (q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2) * gaussianBinom q (N - n) n

/-- `S q 0 = 1`. -/
@[simp] theorem schurSum_zero (q : ℂ) : schurSum q 0 = 1 := by
  simp [schurSum]

/-- `S q 1 = 1`. -/
@[simp] theorem schurSum_one (q : ℂ) : schurSum q 1 = 1 := by
  simp [schurSum, Finset.sum_range_succ, gaussianBinom]





/-! ### Schur recurrence for `schurSum`

The crux of Step 1: `schurSum q (N+2) = schurSum q (N+1) + q^(N+1)·schurSum q N`.

Proof (verified by hand, exponent algebra):

`S q (N+2) = ∑_n q^(n²)·[N+2-n choose n]_q`. Apply gaussianBinom Pascal
(`[m+1 choose k+1]_q = [m choose k+1]_q + q^(m-k)·[m choose k]_q` with
`m=N+1-n, k=n-1`):

`[N+2-n choose n]_q = [N+1-n choose n]_q + q^(N+2-2n)·[N+1-n choose n-1]_q`

So `S q (N+2) = S q (N+1) + ∑_n q^(n²+N+2-2n)·[N+1-n choose n-1]_q`.
Reindex `n = m+1`: `q^((m+1)²+N+2-2(m+1)) = q^(m²+N+1)`, and
`[N+1-(m+1) choose m]_q = [N-m choose m]_q`. So the second sum
`= q^(N+1)·∑_m q^(m²)·[N-m choose m]_q = q^(N+1)·S q N`. ∎

The Lean formalization of this Finset reindex + Pascal split is in
`schurSum_recurrence` (below), and `rrPoly_eq_schurSum` follows by
two-step induction. -/

/-- Pointwise exponent identity for the Schur recurrence's second sum:
`q^((n+1)²+(N-n)-n)·B(N-n,n) = q^(N+1)·q^(n²)·B(N-n,n)`.
Holds for ALL n: if `2n ≤ N` the exponents match; else `B(N-n,n)=0`. -/
private theorem schur_termB_eq (q : ℂ) (N n : ℕ) :
    q ^ ((n + 1) ^ 2 + ((N - n) - n)) * gaussianBinom q (N - n) n =
      q ^ (N + 1) * (q ^ (n ^ 2) * gaussianBinom q (N - n) n) := by
  by_cases h2n : 2 * n ≤ N
  · -- exponents agree: (n+1)² + (N-n-n) = (n+1)² + (N-2n) = n²+2n+1+N-2n = N+1+n²
    have hsub : (N - n) - n = N - 2 * n := by omega
    have hexp : (n + 1) ^ 2 + ((N - n) - n) = (N + 1) + n ^ 2 := by
      rw [hsub]; ring_nf; omega
    rw [hexp, pow_add]
    ring
  · -- 2n > N ⇒ N - n < n ⇒ gaussianBinom q (N-n) n = 0
    have hlt : N - n < n := by omega
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q hlt]
    ring

/-- Per-term Pascal expansion of the `schurSum q (N+2)` summand (for `n+1`,
i.e. after peeling the `n=0` term). For `n ≤ N`:
`q^((n+1)²)·B(N+1-n, n+1) = q^((n+1)²)·B(N-n,n+1) + q^(N+1)·q^(n²)·B(N-n,n)`. -/
private theorem schur_pascal_term (q : ℂ) (N n : ℕ) (hn : n ≤ N) :
    q ^ ((n + 1) ^ 2) * gaussianBinom q (N + 1 - n) (n + 1) =
      q ^ ((n + 1) ^ 2) * gaussianBinom q (N - n) (n + 1) +
      q ^ (N + 1) * (q ^ (n ^ 2) * gaussianBinom q (N - n) n) := by
  have hNn : N + 1 - n = (N - n) + 1 := by omega
  rw [hNn]
  -- gaussianBinom q ((N-n)+1) (n+1) = B(N-n, n+1) + q^((N-n)-n)·B(N-n, n)  [def Pascal]
  show q ^ ((n + 1) ^ 2) *
      (gaussianBinom q (N - n) (n + 1) + q ^ ((N - n) - n) * gaussianBinom q (N - n) n) = _
  rw [mul_add]
  congr 1
  rw [← mul_assoc, ← pow_add]
  exact schur_termB_eq q N n

/-- **The Schur recurrence**: `schurSum q (N+2) = schurSum q (N+1) + q^(N+1)·schurSum q N`. -/
theorem schurSum_recurrence (q : ℂ) (N : ℕ) :
    schurSum q (N + 2) = schurSum q (N + 1) + q ^ (N + 1) * schurSum q N := by
  -- schurSum q (N+2) = ∑ n ∈ range(N+3), q^(n²)·B(N+2-n, n).
  -- Peel n=0: = B(N+2,0) + ∑ n ∈ range(N+2), q^((n+1)²)·B(N+1-n, n+1).
  rw [schurSum, Finset.sum_range_succ']
  simp only [Nat.zero_eq, pow_zero, one_mul, Nat.sub_zero, gaussianBinom_zero_right]
  -- Drop the n = N+1 term in range(N+2) (it's 0): B(N+1-(N+1), (N+1)+1) = B(0, N+2) = 0.
  rw [Finset.sum_range_succ]
  have h_last_zero :
      q ^ ((N + 1 + 1) ^ 2) * gaussianBinom q (N + 2 - (N + 1 + 1)) (N + 1 + 1) = 0 := by
    have : N + 2 - (N + 1 + 1) = 0 := by omega
    rw [this]
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega : (0 : ℕ) < N + 1 + 1)]
    ring
  rw [h_last_zero, add_zero]
  -- Now: 1 + ∑ n ∈ range(N+1), q^((n+1)²)·B(N+2-(n+1), n+1)
  --    = schurSum q (N+1) + q^(N+1)·schurSum q N.
  -- B(N+2-(n+1), n+1) = B(N+1-n, n+1). Apply schur_pascal_term (n ≤ N).
  have h_sum_eq :
      ∑ n ∈ Finset.range (N + 1),
          q ^ ((n + 1) ^ 2) * gaussianBinom q (N + 2 - (n + 1)) (n + 1) =
      (∑ n ∈ Finset.range (N + 1),
          q ^ ((n + 1) ^ 2) * gaussianBinom q (N - n) (n + 1)) +
      q ^ (N + 1) *
        (∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2) * gaussianBinom q (N - n) n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ N := by
      simp only [Finset.mem_range] at hn; omega
    have hNn2 : N + 2 - (n + 1) = N + 1 - n := by omega
    rw [hNn2]
    rw [schur_pascal_term q N n hn']
  rw [h_sum_eq]
  -- The first sum reindexed = schurSum q (N+1) - 1; the second = schurSum q N.
  -- schurSum q (N+1) = ∑ m ∈ range(N+2), q^(m²)·B(N+1-m, m)
  --   = 1 + ∑ n ∈ range(N+1), q^((n+1)²)·B(N+1-(n+1), n+1)
  --   = 1 + ∑ n ∈ range(N+1), q^((n+1)²)·B(N-n, n+1)
  have h_sN1 :
      schurSum q (N + 1) =
        1 + ∑ n ∈ Finset.range (N + 1),
              q ^ ((n + 1) ^ 2) * gaussianBinom q (N - n) (n + 1) := by
    rw [schurSum, Finset.sum_range_succ']
    have h0 : q ^ ((0 : ℕ) ^ 2) * gaussianBinom q (N + 1 - 0) 0 = 1 := by
      simp
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ N := by simp only [Finset.mem_range] at hn; omega
    congr 2
    omega
  have h_sN : schurSum q N = ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2) * gaussianBinom q (N - n) n :=
    rfl
  rw [h_sN1, h_sN]
  ring

/-- **General reduction**: any `f` matching the RR recurrence + base cases
equals `rrPoly`. Reusable for both `schurSum` and `schurRHS`. -/
theorem rrPoly_eq_of_recurrence (q : ℂ) (f : ℕ → ℂ)
    (h0 : f 0 = 1) (h1 : f 1 = 1)
    (h_rec : ∀ N : ℕ, f (N + 2) = f (N + 1) + q ^ (N + 1) * f N) :
    ∀ N : ℕ, rrPoly q N = f N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | (M + 2) =>
      rw [rrPoly_succ_succ, h_rec M, ih (M + 1) (by omega), ih M (by omega)]

/-- Once the Schur recurrence is available, `rrPoly = schurSum` follows. -/
theorem rrPoly_eq_schurSum_of_recurrence (q : ℂ)
    (h_rec : ∀ N : ℕ, schurSum q (N + 2) =
      schurSum q (N + 1) + q ^ (N + 1) * schurSum q N) :
    ∀ N : ℕ, rrPoly q N = schurSum q N :=
  rrPoly_eq_of_recurrence q (schurSum q) (schurSum_zero q) (schurSum_one q) h_rec

/-- `schurSum` as a `tsum` over all `ℕ` (tail vanishes: for `n ≥ N+1`,
`N - n = 0` and `gaussianBinom q 0 n = 0`). Needed for the Tannery LHS. -/
theorem schurSum_eq_tsum (q : ℂ) (N : ℕ) :
    schurSum q N = ∑' n : ℕ, q ^ (n ^ 2) * gaussianBinom q (N - n) n := by
  rw [schurSum]
  refine (tsum_eq_sum (s := Finset.range (N + 1)) ?_).symm
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  -- n ≥ N+1 ⇒ N - n = 0 ⇒ gaussianBinom q 0 n = 0 (n ≥ 1).
  have hNsub : N - n = 0 := by omega
  rw [hNsub]
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [gaussianBinom]

/-- **The Schur LHS identity**: `rrPoly q N = ∑_{n} q^(n²)·[N-n choose n]_q`.
The Rogers-Ramanujan polynomial equals the Schur finite Gaussian sum. -/
theorem rrPoly_eq_schurSum (q : ℂ) (N : ℕ) : rrPoly q N = schurSum q N :=
  rrPoly_eq_schurSum_of_recurrence q (schurSum_recurrence q) N

/-! ### Tannery LHS — pointwise gaussianBinom limit -/

/-- `qPochhammer q (N - c) → (q;q)_∞` as `N → ∞` (shift by a constant). -/
private theorem tendsto_qPochhammer_sub_const (q : ℂ) (hq : ‖q‖ < 1) (c : ℕ) :
    Tendsto (fun N : ℕ => qPochhammer q (N - c)) atTop
      (𝓝 (PartI.Ch04.eulerPentagonalInfiniteProduct q)) := by
  have h_main := PartI.Ch04.tendsto_eulerPentagonalProductTrunc q hq
  have h_sub : Tendsto (fun N : ℕ => N - c) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + c, fun n hn => by omega⟩
  exact h_main.comp h_sub

/-- Pointwise limit: `gaussianBinom q (N-n) n → 1/qPochhammer q n` as `N → ∞`. -/
theorem tendsto_gaussianBinom_sub (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => gaussianBinom q (N - n) n) atTop
      (𝓝 (1 / qPochhammer q n)) := by
  -- For N ≥ 2n: gaussianBinom q (N-n) n · qPoch q n · qPoch q ((N-n)-n) = qPoch q (N-n).
  -- So gaussianBinom q (N-n) n = qPoch q (N-n) / (qPoch q n · qPoch q (N-2n)).
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have hpn_ne : qPochhammer q n ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq n
  -- Target limit value: E / (qPoch q n · E) = 1/qPoch q n.
  have h_target : (1 : ℂ) / qPochhammer q n = E / (qPochhammer q n * E) := by
    field_simp
  rw [h_target]
  -- Numerator → E, denominator → qPoch q n · E (nonzero), so ratio → E/(qPoch q n · E).
  have h_num : Tendsto (fun N : ℕ => qPochhammer q (N - n)) atTop (𝓝 E) :=
    tendsto_qPochhammer_sub_const q hq n
  have h_den : Tendsto (fun N : ℕ => qPochhammer q n * qPochhammer q (N - 2 * n))
      atTop (𝓝 (qPochhammer q n * E)) :=
    tendsto_const_nhds.mul (tendsto_qPochhammer_sub_const q hq (2 * n))
  have h_den_ne : qPochhammer q n * E ≠ 0 := mul_ne_zero hpn_ne hE_ne
  have h_ratio :
      Tendsto (fun N : ℕ =>
        qPochhammer q (N - n) / (qPochhammer q n * qPochhammer q (N - 2 * n)))
        atTop (𝓝 (E / (qPochhammer q n * E))) :=
    h_num.div h_den h_den_ne
  refine h_ratio.congr' ?_
  -- Eventually (N ≥ 2n): gaussianBinom = the ratio (closed form).
  filter_upwards [Filter.eventually_atTop.mpr ⟨2 * n, fun N hN => hN⟩] with N hN
  have hle : n ≤ N - n := by omega
  have hclosed := PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q (N - n) n hle
  have hsub2 : (N - n) - n = N - 2 * n := by omega
  rw [hsub2] at hclosed
  -- gaussianBinom q (N-n) n = qPoch q (N-n) / (qPoch q n · qPoch q (N-2n))
  have hpn2_ne : qPochhammer q (N - 2 * n) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq (N - 2 * n)
  rw [div_eq_iff (mul_ne_zero hpn_ne hpn2_ne)]
  linear_combination -hclosed

/-! ### Schur RHS — parity-split theta-Gaussian finite sum (FORM UNRESOLVED)

**Sanity-check failure (2026-05-15)**: the naively-stated Schur RHS form

`d_{2M} = ∑_{j=-M}^{M} (-1)^j q^(j(5j+1)/2) [2M choose M-j]_q`

does NOT satisfy `d_2 = 1 + q`. Direct computation at `M=1` (j ∈ {-1,0,1}):
`(-1)·q²·[2,2] + 1·q⁰·[2,1] + (-1)·q³·[2,0] = -q² + (1+q) - q³`,
which is `1+q-q²-q³ ≠ 1+q = rrPoly q 2 = schurSum q 2` (both proven above).

So a convention is off: the bottom index is likely `⌊(N-5j)/2⌋` (with `5j`,
not `2j`), OR the polynomial is the H-type `∑ q^(n²+n)[…]`, OR the exponent
differs. This requires a careful literature reference (Andrews,
*The Theory of Partitions*, Thm 7.x; or Sills, *An Invitation to the
Rogers–Ramanujan Identities*) and must NOT be guessed.

**Generalized pentagonal helper** (correct & reusable regardless of the
final bottom-index convention): -/

/-- `j(5j+1)` is even, so `j(5j+1)/2` is exact (generalized pentagonal). -/
theorem two_dvd_j_5j_add_one (j : ℤ) : (2 : ℤ) ∣ j * (5 * j + 1) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (5 * j + 1), by rw [hm]; ring⟩
  · exact ⟨j * (5 * m + 3), by rw [hm]; ring⟩

/-- Generalized pentagonal exponent `j(5j+1)/2` as a `ℕ` (always `≥ 0`). -/
noncomputable def pentExp5 (j : ℤ) : ℕ := (j * (5 * j + 1) / 2).toNat

/-- The pentagonal exponent is always nonnegative: `0 ≤ j(5j+1)/2`. -/
theorem pent_int_nonneg (j : ℤ) : 0 ≤ j * (5 * j + 1) / 2 := by
  have hdvd := two_dvd_j_5j_add_one j
  have hprod : 0 ≤ j * (5 * j + 1) := by nlinarith [sq_nonneg j, sq_nonneg (j + 1)]
  omega

/-- **Core pentagonal recurrence** (ChatGPT structure): `P_j - P_{j-1} = 5j - 2`,
i.e. `j(5j+1)/2 = (j-1)(5(j-1)+1)/2 + (5j-2)`. -/
theorem pent_int_succ (j : ℤ) :
    j * (5 * j + 1) / 2 = (j - 1) * (5 * (j - 1) + 1) / 2 + (5 * j - 2) := by
  -- Pure-ring: j(5j+1) = (j-1)(5(j-1)+1) + 2(5j-2); then divide (both even).
  have hring : j * (5 * j + 1) = (j - 1) * (5 * (j - 1) + 1) + 2 * (5 * j - 2) := by ring
  have hd1 := two_dvd_j_5j_add_one j
  have hd2 := two_dvd_j_5j_add_one (j - 1)
  omega



/-- Schur bottom index `⌊(n-5j)/2⌋` as a `ℕ`. When `n-5j < 0` we return
`n+1` (out of `[0,n]`, so `gaussianBinom q n (n+1) = 0` — the term vanishes,
matching the true identity where these `j` contribute nothing). For
`n-5j ≥ 0`, `((n-5j)/2 : ℤ).toNat` is the exact floor. -/
noncomputable def schurBottom (n : ℕ) (j : ℤ) : ℕ :=
  if (n : ℤ) - 5 * j < 0 then n + 1
  else (((n : ℤ) - 5 * j) / 2).toNat

/-- Zero-extended integer-bottom Gaussian binomial (ChatGPT-recommended
wrapper for the Schur reindex): `0` when `k ∉ [0, n]`, else `[n choose k]_q`. -/
noncomputable def gBz (q : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then gaussianBinom q n k.toNat else 0

/-- `gBz` vanishes for negative bottom. -/
@[simp] theorem gBz_neg (q : ℂ) (n : ℕ) (k : ℤ) (hk : k < 0) : gBz q n k = 0 := by
  simp only [gBz]; rw [if_neg]; omega

/-- `gBz` vanishes for bottom exceeding `n`. -/
@[simp] theorem gBz_gt (q : ℂ) (n : ℕ) (k : ℤ) (hk : (n : ℤ) < k) : gBz q n k = 0 := by
  simp only [gBz]; rw [if_neg]; omega

/-- `gBz` equals the ordinary Gaussian when the bottom is in range. -/
theorem gBz_eq (q : ℂ) (n : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hn : k ≤ (n : ℤ)) :
    gBz q n k = gaussianBinom q n k.toNat := by
  simp only [gBz]; rw [if_pos ⟨h0, hn⟩]

/-- `gBz` with a `ℕ` bottom (coerced) is just `gaussianBinom` when `k ≤ n`,
and the codebase's `gaussianBinom_eq_zero_of_lt` covers `k > n`. -/
theorem gBz_natCast (q : ℂ) (n k : ℕ) :
    gBz q n (k : ℤ) = gaussianBinom q n k := by
  by_cases hkn : k ≤ n
  · rw [gBz_eq q n (k : ℤ) (by positivity) (by exact_mod_cast hkn)]
    simp
  · rw [gBz_gt q n (k : ℤ) (by exact_mod_cast (by omega : n < k))]
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega : n < k)]

/-- The Schur RHS theta-Gaussian finite sum:
`∑_{j} (-1)^j q^(j(5j+1)/2) · [n choose ⌊(n-5j)/2⌋]_q`,
summed over `j ∈ [-(n+1), n+1]` (finite support; outside, the Gaussian is 0). -/
noncomputable def schurRHS (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
    (-1 : ℂ) ^ j * q ^ pentExp5 j * gaussianBinom q n (schurBottom n j)

/-- `schurRHS` via the `gBz` wrapper (reindex-friendly: clean `ℤ` arithmetic). -/
noncomputable def schurRHSz (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
    (-1 : ℂ) ^ j * q ^ pentExp5 j * gBz q n ((schurBottom n j : ℤ))

/-- The two `schurRHS` formulations agree (per-`j`: `gBz_natCast`). -/
theorem schurRHS_eq_schurRHSz (q : ℂ) (n : ℕ) : schurRHS q n = schurRHSz q n := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gBz_natCast]





/-- Sanity: `schurRHS q 0 = 1`. Only `j=0`: `[0 choose 0]_q = 1`. -/
theorem schurRHS_zero (q : ℂ) : schurRHS q 0 = 1 := by
  have hset : Finset.Icc (-(((0 : ℕ) : ℤ)) - 1) (((0 : ℕ) : ℤ) + 1) =
      ({-1, 0, 1} : Finset ℤ) := by decide
  rw [schurRHS, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, pentExp5, schurBottom,
    gaussianBinom, Int.fdiv]





/-- Sanity: `schurRHS q 1 = 1 = rrPoly q 1`. -/
theorem schurRHS_one (q : ℂ) : schurRHS q 1 = 1 := by
  have hset : Finset.Icc (-(((1 : ℕ) : ℤ)) - 1) (((1 : ℕ) : ℤ) + 1) =
      ({-2, -1, 0, 1, 2} : Finset ℤ) := by decide
  rw [schurRHS, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, pentExp5, schurBottom,
    gaussianBinom, Int.fdiv]

/-! ### Schur recurrence via carry-telescope (ChatGPT extended-pro skeleton) -/

/-- Raw integer floor bottom `⌊(n-5j)/2⌋` (no `if`, clean ℤ arithmetic). -/
private noncomputable def schurB (n : ℕ) (j : ℤ) : ℤ :=
  ((n : ℤ) - 5 * j) / 2

/-- `schurRHSz` term with the raw floor bottom. -/
private noncomputable def schurTermZ' (q : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ pentExp5 j * gBz q n (schurB n j)

/-- `gBz` at `schurBottom` equals `gBz` at the raw floor `schurB`
(both `0` in the out-of-range branch). -/
private lemma gBz_schurBottom_eq_floor (q : ℂ) (n : ℕ) (j : ℤ) :
    gBz q n ((schurBottom n j : ℤ)) = gBz q n (schurB n j) := by
  unfold schurBottom schurB
  by_cases h : (n : ℤ) - 5 * j < 0
  · rw [if_pos h]
    rw [gBz_gt q n ((n + 1 : ℕ) : ℤ) (by push_cast; omega)]
    rw [gBz_neg q n _ (by omega)]
  · rw [if_neg h]
    have hnonneg : 0 ≤ ((n : ℤ) - 5 * j) / 2 := by omega
    rw [Int.toNat_of_nonneg hnonneg]

/-- `schurRHSz` rewritten with the raw-floor term. -/
private lemma schurRHSz_floor (q : ℂ) (n : ℕ) :
    schurRHSz q n =
      ∑ j ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), schurTermZ' q n j := by
  unfold schurRHSz schurTermZ'
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gBz_schurBottom_eq_floor]

/-- Common reindex range (wide enough for `N`, `N+1`, `N+2`). -/
private noncomputable def bigJ (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ) - 3) ((N : ℤ) + 3)

/-- Left out-of-range terms vanish (`schurB` exceeds `n`). -/
private lemma schurTermZ'_left_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : j < -(n : ℤ) - 1) :
    schurTermZ' q n j = 0 := by
  unfold schurTermZ' schurB
  rw [gBz_gt q n _ (by omega)]
  ring

/-- Right out-of-range terms vanish (`schurB` negative). -/
private lemma schurTermZ'_right_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : (n : ℤ) + 1 < j) :
    schurTermZ' q n j = 0 := by
  unfold schurTermZ' schurB
  rw [gBz_neg q n _ (by omega)]
  ring

/-- Normalize `schurRHSz q n` to the common `bigJ N` range, for any
`N ≤ n ≤ N+2` (out-of-range terms are zero). -/
private lemma schurRHSz_common_range (q : ℂ) (N n : ℕ)
    (hn₁ : N ≤ n) (hn₂ : n ≤ N + 2) :
    schurRHSz q n = ∑ j ∈ bigJ N, schurTermZ' q n j := by
  rw [schurRHSz_floor]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [bigJ, Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ hjSmall
    simp only [Finset.mem_Icc, not_and, not_le] at hjSmall
    by_cases hlo : -(n : ℤ) - 1 ≤ j
    · exact schurTermZ'_right_zero q n j (by have := hjSmall hlo; omega)
    · exact schurTermZ'_left_zero q n j (by omega)

/-! #### Unconditional single-step q-Pascal (via gBz zero-extension) -/

/-- `gBz q n 0 = 1`. -/
private lemma gBz_zero_right (q : ℂ) (n : ℕ) : gBz q n 0 = 1 := by
  simp [gBz]

/-- Single-step **lower** q-Pascal, all integer `k`:
`gBz (n+1) k = gBz n k + q^(n+1-k) · gBz n (k-1)`. -/
private theorem gBz_lower1 (q : ℂ) (n : ℕ) (k : ℤ) :
    gBz q (n + 1) k =
      gBz q n k + q ^ ((n : ℤ) + 1 - k).toNat * gBz q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [gBz_neg q (n + 1) k hk, gBz_neg q n k hk, gBz_neg q n (k - 1) (by omega)]
    ring
  · subst hk
    rw [gBz_zero_right, gBz_zero_right, gBz_neg q n ((0 : ℤ) - 1) (by norm_num)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
        gBz_natCast, gBz_natCast, gBz_natCast]
    by_cases hln : l + 1 ≤ n
    · have hrec : gaussianBinom q (n + 1) (l + 1) =
          gaussianBinom q n (l + 1) + q ^ (n - l) * gaussianBinom q n l := rfl
      rw [hrec,
          show ((n : ℤ) + 1 - ((l + 1 : ℕ) : ℤ)).toNat = n - l by push_cast; omega]
    · by_cases hnl : n = l
      · rw [← hnl, PartI.Ch03.gaussianBinom_self, PartI.Ch03.gaussianBinom_self,
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
            show ((n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)).toNat = 0 by push_cast; omega]
        ring
      · rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n + 1 < l + 1 by omega),
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n < l + 1 by omega),
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n < l by omega)]
        ring

/-- Single-step **upper** q-Pascal, all integer `k`:
`gBz (n+1) k = q^k · gBz n k + gBz n (k-1)`. -/
private theorem gBz_upper1 (q : ℂ) (n : ℕ) (k : ℤ) :
    gBz q (n + 1) k = q ^ k.toNat * gBz q n k + gBz q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [gBz_neg q (n + 1) k hk, gBz_neg q n k hk, gBz_neg q n (k - 1) (by omega)]
    ring
  · subst hk
    rw [gBz_zero_right, gBz_zero_right, gBz_neg q n ((0 : ℤ) - 1) (by norm_num)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Int.toNat_natCast,
        show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
        gBz_natCast, gBz_natCast, gBz_natCast]
    by_cases hln : l + 1 ≤ n
    · exact PartI.Ch03.gaussianBinom_pascal_alt q n l (by omega)
    · by_cases hnl : n = l
      · rw [← hnl, PartI.Ch03.gaussianBinom_self, PartI.Ch03.gaussianBinom_self,
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
        ring
      · rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n + 1 < l + 1 by omega),
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n < l + 1 by omega),
            PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show n < l by omega)]
        ring

/-! #### Local q-binomial residual identities (Schur 1917 combinatorial core)

Two-Pascal-step cancellation: `gBz(N+2)(b+1)` reduced via one upper and one
lower single-step q-Pascal, with the cross term killed because either the
`toNat` exponents sum to `N+1` (when `0 ≤ b ≤ N`) or `gBz q N b = 0`. -/

/-- Even-parity residual (`B_{N+1}=B_N`). -/
theorem gBz_even_residual (q : ℂ) (N : ℕ) (b : ℤ) :
    gBz q (N + 2) (b + 1) - gBz q (N + 1) b - q ^ (N + 1) * gBz q N b
      = q ^ (b + 1).toNat * gBz q N (b + 1) := by
  have hN2 : N + 1 + 1 = N + 2 := by omega
  have hup := gBz_upper1 q (N + 1) (b + 1)
  rw [hN2, show (b + 1 : ℤ) - 1 = b from by ring] at hup
  have hlo := gBz_lower1 q N (b + 1)
  rw [show (b + 1 : ℤ) - 1 = b from by ring] at hlo
  have hkill2 :
      q ^ (b + 1).toNat * (q ^ ((N : ℤ) + 1 - (b + 1)).toNat * gBz q N b)
        = q ^ (N + 1) * gBz q N b := by
    by_cases hb : 0 ≤ b ∧ b ≤ (N : ℤ)
    · obtain ⟨hb0, hbN⟩ := hb
      have he : (b + 1).toNat + ((N : ℤ) + 1 - (b + 1)).toNat = N + 1 := by omega
      rw [← mul_assoc, ← pow_add, he]
    · have hz : gBz q N b = 0 := by
        rcases not_and_or.mp hb with h | h
        · exact gBz_neg q N b (by omega)
        · exact gBz_gt q N b (by omega)
      rw [hz]; ring
  rw [hup, hlo, mul_add, hkill2]
  ring

/-- Odd-parity residual (`B_{N+1}=B_N+1`). -/
theorem gBz_odd_residual (q : ℂ) (N : ℕ) (b : ℤ) :
    gBz q (N + 2) (b + 1) - gBz q (N + 1) (b + 1) - q ^ (N + 1) * gBz q N b
      = q ^ ((N : ℤ) + 1 - b).toNat * gBz q N (b - 1) := by
  have hN2 : N + 1 + 1 = N + 2 := by omega
  have hexp : ((N + 1 : ℕ) : ℤ) + 1 - (b + 1) = (N : ℤ) + 1 - b := by push_cast; ring
  have hlo2 := gBz_lower1 q (N + 1) (b + 1)
  rw [hN2, show (b + 1 : ℤ) - 1 = b from by ring, hexp] at hlo2
  have hup2 := gBz_upper1 q N b
  have hkill2 :
      q ^ ((N : ℤ) + 1 - b).toNat * (q ^ b.toNat * gBz q N b)
        = q ^ (N + 1) * gBz q N b := by
    by_cases hb : 0 ≤ b ∧ b ≤ (N : ℤ)
    · obtain ⟨hb0, hbN⟩ := hb
      have he : ((N : ℤ) + 1 - b).toNat + b.toNat = N + 1 := by omega
      rw [← mul_assoc, ← pow_add, he]
    · have hz : gBz q N b = 0 := by
        rcases not_and_or.mp hb with h | h
        · exact gBz_neg q N b (by omega)
        · exact gBz_gt q N b (by omega)
      rw [hz]; ring
  rw [hlo2, hup2, mul_add, hkill2]
  ring

/-- **Schur's identity** reduced to its recurrence: GIVEN that `schurRHS`
satisfies the RR recurrence, `rrPoly q N = schurRHS q N`. The hypothesis
`schurRHS_recurrence` is Schur's 1917 theorem (pentagonal reindex `j↦j±1`
in the q-Pascal split) — the remaining hard piece. -/
theorem rrPoly_eq_schurRHS_of_recurrence (q : ℂ)
    (h_rec : ∀ N : ℕ, schurRHS q (N + 2) =
      schurRHS q (N + 1) + q ^ (N + 1) * schurRHS q N) :
    ∀ N : ℕ, rrPoly q N = schurRHS q N :=
  rrPoly_eq_of_recurrence q (schurRHS q) (schurRHS_zero q) (schurRHS_one q) h_rec



/-! #### Carry-telescope proof of the Schur recurrence (unconditional) -/

/-- Per-`j` residual of the RR recurrence (with the raw-floor term). -/
private noncomputable def schurResidual (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  schurTermZ' q (N + 2) j - schurTermZ' q (N + 1) j
    - q ^ (N + 1) * schurTermZ' q N j

/-- Telescoping carry: nonzero only on the even-parity residues. -/
private noncomputable def schurCarry (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  if ((N : ℤ) - 5 * j) % 2 = 0 then
    (-1 : ℂ) ^ j * q ^ (pentExp5 j + (schurB N j + 1).toNat)
      * gBz q N (schurB N j + 1)
  else 0

/-- **Carry certificate**: `residual j = carry j - carry (j+1)`. The even
and odd parity cases use `gBz_even_residual` / `gBz_odd_residual` together
with the pentagonal recurrence `pent_int_succ` for the exponent bookkeeping. -/
private lemma schurResidual_eq_carry_sub (q : ℂ) (N : ℕ) (j : ℤ) :
    schurResidual q N j = schurCarry q N j - schurCarry q N (j + 1) := by
  have hB2 : schurB (N + 2) j = schurB N j + 1 := by unfold schurB; omega
  by_cases hpar : ((N : ℤ) - 5 * j) % 2 = 0
  · have hB1 : schurB (N + 1) j = schurB N j := by unfold schurB; omega
    have hpar_next : ((N : ℤ) - 5 * (j + 1)) % 2 ≠ 0 := by omega
    unfold schurResidual schurTermZ' schurCarry
    rw [hB2, hB1, if_pos hpar, if_neg hpar_next,
        show q ^ (pentExp5 j + (schurB N j + 1).toNat)
          = q ^ pentExp5 j * q ^ (schurB N j + 1).toNat from pow_add q _ _]
    linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5 j) *
      gBz_even_residual q N (schurB N j)
  · have hB1 : schurB (N + 1) j = schurB N j + 1 := by unfold schurB; omega
    have hpar_next : ((N : ℤ) - 5 * (j + 1)) % 2 = 0 := by omega
    have hBnext : schurB N (j + 1) + 1 = schurB N j - 1 := by unfold schurB; omega
    have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    have hres := gBz_odd_residual q N (schurB N j)
    by_cases hz : gBz q N (schurB N j - 1) = 0
    · unfold schurResidual schurTermZ' schurCarry
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next]
      simp only [hz, mul_zero, zero_mul, sub_zero, zero_sub] at hres ⊢
      linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5 j) * hres
    · have hb_range : 1 ≤ schurB N j ∧ schurB N j ≤ (N : ℤ) + 1 := by
        by_contra hcon
        apply hz
        rcases not_and_or.mp hcon with h | h
        · exact gBz_neg q N _ (by unfold schurB at *; omega)
        · exact gBz_gt q N _ (by unfold schurB at *; omega)
      obtain ⟨hb1, hb2⟩ := hb_range
      have hexp : pentExp5 j + ((N : ℤ) + 1 - schurB N j).toNat
                = pentExp5 (j + 1) + (schurB N j - 1).toNat := by
        have h1 := pent_int_nonneg j
        have h2 := pent_int_nonneg (j + 1)
        have h3 := pent_int_succ (j + 1)
        simp only [show ((j : ℤ) + 1) - 1 = j from by ring] at h3
        have hpar' : ((N : ℤ) - 5 * j) % 2 ≠ 0 := hpar
        simp only [pentExp5, schurB] at *
        omega
      unfold schurResidual schurTermZ' schurCarry
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next, hsign,
          show q ^ (pentExp5 (j + 1) + (schurB N j - 1).toNat)
            = q ^ pentExp5 j * q ^ ((N : ℤ) + 1 - schurB N j).toNat from by
            rw [← hexp]; exact pow_add q _ _]
      linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5 j) *
        gBz_odd_residual q N (schurB N j)

/-- Finite telescoping over an integer `Icc` of width `n`. -/
lemma sumIcc_sub_telescope (F : ℤ → ℂ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc a (a + (n : ℤ) - 1), (F j - F (j + 1))
      = F a - F (a + (n : ℤ)) := by
  induction n with
  | zero => simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ a + ((0 : ℕ) : ℤ) - 1)]
  | succ k ih =>
      have hsplit : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ) - 1)
          = insert (a + (k : ℤ)) (Finset.Icc a (a + (k : ℤ) - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 from by push_cast; ring]
      ring

/-- The carry vanishes at the left endpoint of `bigJ N`. -/
private lemma schurCarry_left_zero (q : ℂ) (N : ℕ) :
    schurCarry q N (-(N : ℤ) - 3) = 0 := by
  unfold schurCarry
  by_cases h : ((N : ℤ) - 5 * (-(N : ℤ) - 3)) % 2 = 0
  · rw [if_pos h,
        gBz_gt q N (schurB N (-(N : ℤ) - 3) + 1) (by unfold schurB; omega)]
    ring
  · rw [if_neg h]

/-- The carry vanishes past the right endpoint of `bigJ N`. -/
private lemma schurCarry_right_zero (q : ℂ) (N : ℕ) :
    schurCarry q N ((N : ℤ) + 4) = 0 := by
  unfold schurCarry
  by_cases h : ((N : ℤ) - 5 * ((N : ℤ) + 4)) % 2 = 0
  · rw [if_pos h,
        gBz_neg q N (schurB N ((N : ℤ) + 4) + 1) (by unfold schurB; omega)]
    ring
  · rw [if_neg h]

/-- The full residual sum telescopes to `0`. -/
private lemma schurResidual_sum_zero (q : ℂ) (N : ℕ) :
    ∑ j ∈ bigJ N, schurResidual q N j = 0 := by
  rw [Finset.sum_congr rfl (fun j _ => schurResidual_eq_carry_sub q N j)]
  have ha : -(↑N : ℤ) - 3 + ((2 * N + 7 : ℕ) : ℤ) - 1 = (↑N : ℤ) + 3 := by
    push_cast; ring
  have hr : -(↑N : ℤ) - 3 + ((2 * N + 7 : ℕ) : ℤ) = (↑N : ℤ) + 4 := by
    push_cast; ring
  have htel := sumIcc_sub_telescope (fun j => schurCarry q N j)
    (-(↑N : ℤ) - 3) (2 * N + 7)
  rw [ha] at htel
  rw [bigJ, htel, hr, schurCarry_left_zero, schurCarry_right_zero]
  ring

/-- **Schur's 1917 recurrence** (unconditional): `schurRHSz` satisfies the
Rogers-Ramanujan recurrence `d_{N+2} = d_{N+1} + q^{N+1} d_N`. -/
theorem schurRHSz_recurrence (q : ℂ) (N : ℕ) :
    schurRHSz q (N + 2) =
      schurRHSz q (N + 1) + q ^ (N + 1) * schurRHSz q N := by
  have h := schurResidual_sum_zero q N
  have hsum : ∑ j ∈ bigJ N, schurResidual q N j
      = (∑ j ∈ bigJ N, schurTermZ' q (N + 2) j)
        - (∑ j ∈ bigJ N, schurTermZ' q (N + 1) j)
        - q ^ (N + 1) * ∑ j ∈ bigJ N, schurTermZ' q N j := by
    simp only [schurResidual, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum,
      ← schurRHSz_common_range q N (N + 2) (by omega) (by omega),
      ← schurRHSz_common_range q N (N + 1) (by omega) (by omega),
      ← schurRHSz_common_range q N N (by omega) (by omega)] at h
  linear_combination h

/-- **Schur's 1917 recurrence** for `schurRHS`. -/
theorem schurRHS_recurrence (q : ℂ) (N : ℕ) :
    schurRHS q (N + 2) = schurRHS q (N + 1) + q ^ (N + 1) * schurRHS q N := by
  rw [schurRHS_eq_schurRHSz, schurRHS_eq_schurRHSz, schurRHS_eq_schurRHSz]
  exact schurRHSz_recurrence q N

/-- **Schur's identity** (unconditional): `rrPoly q N = schurRHS q N`. -/
theorem rrPoly_eq_schurRHS (q : ℂ) (N : ℕ) : rrPoly q N = schurRHS q N :=
  rrPoly_eq_schurRHS_of_recurrence q (fun N => schurRHS_recurrence q N) N

/-- **Finite Rogers-Ramanujan / Schur identity** (unconditional):
`∑_n q^(n²)·[N-n choose n]_q = ∑_j (-1)^j q^(j(5j+1)/2)·[N choose ⌊(N-5j)/2⌋]_q`. -/
theorem schurSum_eq_schurRHS (q : ℂ) (N : ℕ) : schurSum q N = schurRHS q N := by
  rw [← rrPoly_eq_schurSum q N, rrPoly_eq_schurRHS q N]

end Complex

end Ch07
end PartII
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Rogers-Ramanujan SECOND identity, Step 1 (H-type Schur)

Parallel to `Chapter07_RRStep1` (the G/first identity) for the H/second
identity. The H-finite-LHS is `∑_n q^{n²+n}·[N-n choose n]_q` (the `a=1`
Rogers-Ramanujan polynomial, `rrJInf q q` in the limit).

The H-Schur polynomial recurrence and RHS convention are **derived and
sanity-checked** here (same methodology that caught/corrected the G-side
`5j` floor convention), not assumed.

Target: `rrJInf q q · (q;q)_∞ = ∑'_j (-1)^j q^(j(5j+3)/2)` (h_step2).
See `docs/RR_step1_schur.md`.
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Complex

open Filter Topology

/-- The H-type Rogers-Ramanujan / Schur polynomial `e_N`, defined by
`e_0 = e_1 = 1`, `e_{N+2} = e_{N+1} + q^{N+2}·e_N`. The exponent `N+2`
(vs `N+1` for the G-polynomial `rrPoly`) is **derived** from the
`∑ q^{n²+n}[N-n choose n]_q` sanity values `e_2 = 1+q²`, `e_3 = 1+q²+q³`. -/
noncomputable def rrPolyH (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | (N + 2) => rrPolyH q (N + 1) + q ^ (N + 2) * rrPolyH q N

@[simp] theorem rrPolyH_zero (q : ℂ) : rrPolyH q 0 = 1 := rfl
@[simp] theorem rrPolyH_one (q : ℂ) : rrPolyH q 1 = 1 := rfl

/-- The defining recurrence (wrapper for `N + 2`). -/
theorem rrPolyH_succ_succ (q : ℂ) (N : ℕ) :
    rrPolyH q (N + 2) = rrPolyH q (N + 1) + q ^ (N + 2) * rrPolyH q N := rfl







/-- The H-Schur finite sum `Sʜ q N := ∑_{n=0}^{N} q^(n²+n)·[N-n choose n]_q`
(the `a=1` Rogers-Ramanujan finite LHS). -/
noncomputable def schurSumH (q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n

/-- `Sʜ q 0 = 1`. -/
@[simp] theorem schurSumH_zero (q : ℂ) : schurSumH q 0 = 1 := by
  simp [schurSumH]

/-- `Sʜ q 1 = 1`. -/
@[simp] theorem schurSumH_one (q : ℂ) : schurSumH q 1 = 1 := by
  simp [schurSumH, Finset.sum_range_succ, gaussianBinom]





/-! ### H-Schur recurrence (parallel to the G-side `schurSum_recurrence`) -/

/-- H-analog of `schur_termB_eq`: the exponent identity for the second
sum, `(n+1)²+(n+1)+((N-n)-n) = (N+2)+(n²+n)` when `2n ≤ N`, else `B = 0`. -/
private theorem schurH_termB_eq (q : ℂ) (N n : ℕ) :
    q ^ ((n + 1) ^ 2 + (n + 1) + ((N - n) - n)) * gaussianBinom q (N - n) n =
      q ^ (N + 2) * (q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) := by
  by_cases h2n : 2 * n ≤ N
  · have hsub : (N - n) - n = N - 2 * n := by omega
    have hexp : (n + 1) ^ 2 + (n + 1) + ((N - n) - n) = (N + 2) + (n ^ 2 + n) := by
      rw [hsub]; ring_nf; omega
    rw [hexp, pow_add]
    ring
  · have hlt : N - n < n := by omega
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q hlt]
    ring

/-- H-analog of `schur_pascal_term`. -/
private theorem schurH_pascal_term (q : ℂ) (N n : ℕ) (hn : n ≤ N) :
    q ^ ((n + 1) ^ 2 + (n + 1)) * gaussianBinom q (N + 1 - n) (n + 1) =
      q ^ ((n + 1) ^ 2 + (n + 1)) * gaussianBinom q (N - n) (n + 1) +
      q ^ (N + 2) * (q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) := by
  have hNn : N + 1 - n = (N - n) + 1 := by omega
  rw [hNn]
  show q ^ ((n + 1) ^ 2 + (n + 1)) *
      (gaussianBinom q (N - n) (n + 1)
        + q ^ ((N - n) - n) * gaussianBinom q (N - n) n) = _
  rw [mul_add]
  congr 1
  rw [← mul_assoc, ← pow_add]
  exact schurH_termB_eq q N n

/-- **The H-Schur recurrence**:
`schurSumH q (N+2) = schurSumH q (N+1) + q^(N+2)·schurSumH q N`. -/
theorem schurSumH_recurrence (q : ℂ) (N : ℕ) :
    schurSumH q (N + 2) = schurSumH q (N + 1) + q ^ (N + 2) * schurSumH q N := by
  rw [schurSumH, Finset.sum_range_succ']
  simp only [Nat.zero_eq, pow_zero, one_mul, Nat.sub_zero, gaussianBinom_zero_right]
  rw [Finset.sum_range_succ]
  have h_last_zero :
      q ^ ((N + 1 + 1) ^ 2 + (N + 1 + 1))
          * gaussianBinom q (N + 2 - (N + 1 + 1)) (N + 1 + 1) = 0 := by
    have : N + 2 - (N + 1 + 1) = 0 := by omega
    rw [this, PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega : (0 : ℕ) < N + 1 + 1)]
    ring
  rw [h_last_zero, add_zero]
  have h_sum_eq :
      ∑ n ∈ Finset.range (N + 1),
          q ^ ((n + 1) ^ 2 + (n + 1)) * gaussianBinom q (N + 2 - (n + 1)) (n + 1) =
      (∑ n ∈ Finset.range (N + 1),
          q ^ ((n + 1) ^ 2 + (n + 1)) * gaussianBinom q (N - n) (n + 1)) +
      q ^ (N + 2) *
        (∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ N := by simp only [Finset.mem_range] at hn; omega
    have hNn2 : N + 2 - (n + 1) = N + 1 - n := by omega
    rw [hNn2, schurH_pascal_term q N n hn']
  rw [h_sum_eq]
  have h_sN1 :
      schurSumH q (N + 1) =
        1 + ∑ n ∈ Finset.range (N + 1),
              q ^ ((n + 1) ^ 2 + (n + 1)) * gaussianBinom q (N - n) (n + 1) := by
    rw [schurSumH, Finset.sum_range_succ']
    have h0 : q ^ ((0 : ℕ) ^ 2 + 0) * gaussianBinom q (N + 1 - 0) 0 = 1 := by simp
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ N := by simp only [Finset.mem_range] at hn; omega
    congr 2
    omega
  have h_sN :
      schurSumH q N
        = ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n := rfl
  rw [h_sN1, h_sN]
  ring

/-- H-analog of `rrPoly_eq_of_recurrence` (recurrence weight `q^(N+2)`). -/
theorem rrPolyH_eq_of_recurrence (q : ℂ) (f : ℕ → ℂ)
    (h0 : f 0 = 1) (h1 : f 1 = 1)
    (h_rec : ∀ N : ℕ, f (N + 2) = f (N + 1) + q ^ (N + 2) * f N) :
    ∀ N : ℕ, rrPolyH q N = f N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | (M + 2) =>
      rw [rrPolyH_succ_succ, h_rec M, ih (M + 1) (by omega), ih M (by omega)]

/-- **The H-Schur LHS identity**: `rrPolyH q N = ∑_n q^(n²+n)·[N-n choose n]_q`. -/
theorem rrPolyH_eq_schurSumH (q : ℂ) (N : ℕ) : rrPolyH q N = schurSumH q N :=
  rrPolyH_eq_of_recurrence q (schurSumH q) (schurSumH_zero q) (schurSumH_one q)
    (schurSumH_recurrence q) N

/-- `schurSumH` as a `tsum` over all `ℕ` (tail vanishes). -/
theorem schurSumH_eq_tsum (q : ℂ) (N : ℕ) :
    schurSumH q N = ∑' n : ℕ, q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n := by
  rw [schurSumH]
  refine (tsum_eq_sum (s := Finset.range (N + 1)) ?_).symm
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hNsub : N - n = 0 := by omega
  rw [hNsub]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [gaussianBinom]

/-! ### H-pentagonal exponent `j(5j+3)/2`

Fixed by `theta_sum_2_eq_jacobiSeries` (Ch04: `∑'_j (-1)^j q^(j(5j+3)/2)`),
not a guessed convention. Mechanical infrastructure parallel to the
G-side `pentExp5`. -/

/-- `j(5j+3)` is even, so `j(5j+3)/2` is exact. -/
theorem two_dvd_j_5j_add_three (j : ℤ) : (2 : ℤ) ∣ j * (5 * j + 3) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (5 * j + 3), by rw [hm]; ring⟩
  · exact ⟨j * (5 * m + 4), by rw [hm]; ring⟩

/-- H-generalized pentagonal exponent `j(5j+3)/2` as a `ℕ`. -/
noncomputable def pentExp5H (j : ℤ) : ℕ := (j * (5 * j + 3) / 2).toNat

/-- `0 ≤ j(5j+3)/2` for all integer `j` (no integer lies in `(-3/5, 0)`). -/
theorem pentH_int_nonneg (j : ℤ) : 0 ≤ j * (5 * j + 3) / 2 := by
  have hdvd := two_dvd_j_5j_add_three j
  have hprod : 0 ≤ j * (5 * j + 3) := by
    by_cases hj : j < 0
    · have h1 : (0 : ℤ) ≤ -j := by omega
      have h2 : (0 : ℤ) ≤ -(5 * j + 3) := by omega
      nlinarith [mul_nonneg h1 h2]
    · have hj' : (0 : ℤ) ≤ j := by omega
      exact mul_nonneg hj' (by linarith)
  omega

/-- Core H-pentagonal recurrence: `Pʜ_j - Pʜ_{j-1} = 5j - 1`,
i.e. `j(5j+3)/2 = (j-1)(5(j-1)+3)/2 + (5j-1)`. -/
theorem pentH_int_succ (j : ℤ) :
    j * (5 * j + 3) / 2 = (j - 1) * (5 * (j - 1) + 3) / 2 + (5 * j - 1) := by
  have hring :
      j * (5 * j + 3) = (j - 1) * (5 * (j - 1) + 3) + 2 * (5 * j - 1) := by ring
  have hd1 := two_dvd_j_5j_add_three j
  have hd2 := two_dvd_j_5j_add_three (j - 1)
  omega



/-! ### H-Schur RHS (theta-Gaussian finite form) — DERIVED + VERIFIED

Derived from the proven LHS recurrence (`rrPolyH_eq_schurSumH`) and
cross-checked against the proven `rrPolyH` oracle at `N = 0..4` (the
same sanctioned methodology that caught the G-side `2j` and `q⁵→q⁶`
errors). See `docs/RR_step1_schur.md` ("RR Step 2 — UNBLOCKED").

Key structural fact: the H form uses **top index `N+1`** (not `N`),
which is exactly what reconciles the `e`-recurrence exponent `q^{N+2}`
with the natural two-`q`-Pascal-step `q^{N+1}`. With top `N+1`, the
*same* G floor `⌊(N-5j)/2⌋` and the H pentagonal `j(5j+3)/2` close it:

`e_N = Σ_j (-1)^j q^{j(5j+3)/2} · [N+1 choose ⌊(N-5j)/2⌋]_q`. -/

/-- Raw integer floor bottom `⌊(N-5j)/2⌋` (no `if` wrapper: `gBz` itself
zero-extends out-of-range, and for every in-range `j` the numerator
`N-5j ≥ 0`, so `Int./` agrees with the genuine floor). -/
noncomputable def schurBottomH (N : ℕ) (j : ℤ) : ℤ := ((N : ℤ) - 5 * j) / 2

/-- The H-Schur RHS: `Σ_j (-1)^j q^{j(5j+3)/2} · [N+1 choose ⌊(N-5j)/2⌋]_q`,
summed over `j ∈ [-(N+1), N+1]` (outside, `gBz` is `0`). Top index `N+1`. -/
noncomputable def schurRHSH (q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1),
    (-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j)

/-- Sanity (build = oracle check vs `rrPolyH q 0 = 1`). -/
theorem schurRHSH_zero (q : ℂ) : schurRHSH q 0 = 1 := by
  have hset : Finset.Icc (-(((0 : ℕ) : ℤ)) - 1) (((0 : ℕ) : ℤ) + 1) =
      ({-1, 0, 1} : Finset ℤ) := by decide
  rw [schurRHSH, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, pentExp5H, schurBottomH,
    gBz, gaussianBinom, Int.fdiv]

/-- Sanity (= `rrPolyH q 1 = 1`). -/
theorem schurRHSH_one (q : ℂ) : schurRHSH q 1 = 1 := by
  have hset : Finset.Icc (-(((1 : ℕ) : ℤ)) - 1) (((1 : ℕ) : ℤ) + 1) =
      ({-2, -1, 0, 1, 2} : Finset ℤ) := by decide
  rw [schurRHSH, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, pentExp5H, schurBottomH,
    gBz, gaussianBinom, Int.fdiv]









/-- **H-Schur identity, conditional reduction** (mirror of the G-side
`rrPoly_eq_schurRHS_of_recurrence`): GIVEN that `schurRHSH` satisfies the
H Rogers-Ramanujan recurrence `e_{N+2} = e_{N+1} + q^{N+2}·e_N`, then
`rrPolyH q N = schurRHSH q N` for all `N`. The hypothesis is Schur's
second finite identity recurrence — the remaining carry-telescope piece
(mirror G `gBz_even/odd_residual` at top index `N+1`). -/
theorem rrPolyH_eq_schurRHSH_of_recurrence (q : ℂ)
    (h_rec : ∀ N : ℕ, schurRHSH q (N + 2) =
      schurRHSH q (N + 1) + q ^ (N + 2) * schurRHSH q N) :
    ∀ N : ℕ, rrPolyH q N = schurRHSH q N :=
  rrPolyH_eq_of_recurrence q (schurRHSH q) (schurRHSH_zero q) (schurRHSH_one q)
    h_rec



/-! ### H-Schur carry-telescope (UNCONDITIONAL recurrence)

Faithful mirror of the G-side `schurResidual_eq_carry_sub` /
`schurRHSz_recurrence` (RRStep1) with top index `N+1`, pentagonal
`j(5j+3)/2`, recurrence weight `q^{N+2}`. Reuses the de-privatized
G-side `gBz_even_residual` / `gBz_odd_residual` at `M = N+1` and
`sumIcc_sub_telescope`. See `docs/RR_step1_schur.md`. -/

/-- Per-`j` H-Schur RHS term (raw-floor bottom, **top index `N+1`**). -/
private noncomputable def schurTermHZ' (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j)

private lemma schurRHSH_eq_sumTerm (q : ℂ) (N : ℕ) :
    schurRHSH q N =
      ∑ j ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1), schurTermHZ' q N j := rfl

/-- Common reindex range (wide enough for `N`, `N+1`, `N+2`). -/
private noncomputable def bigJH (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ) - 3) ((N : ℤ) + 3)

private lemma schurTermHZ'_left_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : j < -(n : ℤ) - 1) : schurTermHZ' q n j = 0 := by
  unfold schurTermHZ' schurBottomH
  rw [gBz_gt q (n + 1) _ (by push_cast; omega)]
  ring

private lemma schurTermHZ'_right_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : (n : ℤ) + 1 < j) : schurTermHZ' q n j = 0 := by
  unfold schurTermHZ' schurBottomH
  rw [gBz_neg q (n + 1) _ (by omega)]
  ring

private lemma schurRHSH_common_range (q : ℂ) (N n : ℕ)
    (hn₁ : N ≤ n) (hn₂ : n ≤ N + 2) :
    schurRHSH q n = ∑ j ∈ bigJH N, schurTermHZ' q n j := by
  rw [schurRHSH_eq_sumTerm]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [bigJH, Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ hjSmall
    simp only [Finset.mem_Icc, not_and, not_le] at hjSmall
    by_cases hlo : -(n : ℤ) - 1 ≤ j
    · exact schurTermHZ'_right_zero q n j (by have := hjSmall hlo; omega)
    · exact schurTermHZ'_left_zero q n j (by omega)

private noncomputable def schurResidualH (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  schurTermHZ' q (N + 2) j - schurTermHZ' q (N + 1) j
    - q ^ (N + 2) * schurTermHZ' q N j

private noncomputable def schurCarryH (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  if ((N : ℤ) - 5 * j) % 2 = 0 then
    (-1 : ℂ) ^ j * q ^ (pentExp5H j + (schurBottomH N j + 1).toNat)
      * gBz q (N + 1) (schurBottomH N j + 1)
  else 0

private lemma schurResidualH_eq_carry_sub (q : ℂ) (N : ℕ) (j : ℤ) :
    schurResidualH q N j = schurCarryH q N j - schurCarryH q N (j + 1) := by
  have hB2 : schurBottomH (N + 2) j = schurBottomH N j + 1 := by
    unfold schurBottomH; omega
  by_cases hpar : ((N : ℤ) - 5 * j) % 2 = 0
  · have hB1 : schurBottomH (N + 1) j = schurBottomH N j := by
      unfold schurBottomH; omega
    have hpar_next : ((N : ℤ) - 5 * (j + 1)) % 2 ≠ 0 := by omega
    unfold schurResidualH schurTermHZ' schurCarryH
    rw [hB2, hB1, if_pos hpar, if_neg hpar_next,
        show q ^ (pentExp5H j + (schurBottomH N j + 1).toNat)
          = q ^ pentExp5H j * q ^ (schurBottomH N j + 1).toNat
          from pow_add q _ _]
    have hres := gBz_even_residual q (N + 1) (schurBottomH N j)
    simp only [show N + 2 + 1 = N + 3 from rfl, show N + 1 + 2 = N + 3 from rfl,
      show N + 1 + 1 = N + 2 from rfl] at hres ⊢
    linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5H j) * hres
  · have hB1 : schurBottomH (N + 1) j = schurBottomH N j + 1 := by
      unfold schurBottomH; omega
    have hpar_next : ((N : ℤ) - 5 * (j + 1)) % 2 = 0 := by omega
    have hBnext : schurBottomH N (j + 1) + 1 = schurBottomH N j - 1 := by
      unfold schurBottomH; omega
    have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    by_cases hz : gBz q (N + 1) (schurBottomH N j - 1) = 0
    · unfold schurResidualH schurTermHZ' schurCarryH
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next]
      have hres := gBz_odd_residual q (N + 1) (schurBottomH N j)
      simp only [show N + 2 + 1 = N + 3 from rfl, show N + 1 + 2 = N + 3 from rfl,
        show N + 1 + 1 = N + 2 from rfl] at hres ⊢
      simp only [hz, mul_zero, zero_mul, sub_zero, zero_sub] at hres ⊢
      linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5H j) * hres
    · have hb_range : 1 ≤ schurBottomH N j ∧ schurBottomH N j ≤ (N : ℤ) + 2 := by
        by_contra hcon
        apply hz
        rcases not_and_or.mp hcon with h | h
        · exact gBz_neg q (N + 1) _ (by unfold schurBottomH at *; omega)
        · exact gBz_gt q (N + 1) _ (by unfold schurBottomH at *; push_cast; omega)
      obtain ⟨hb1, hb2⟩ := hb_range
      have hexp : pentExp5H j + ((N : ℤ) + 2 - schurBottomH N j).toNat
                = pentExp5H (j + 1) + (schurBottomH N j - 1).toNat := by
        have h1 := pentH_int_nonneg j
        have h2 := pentH_int_nonneg (j + 1)
        have h3 := pentH_int_succ (j + 1)
        simp only [show ((j : ℤ) + 1) - 1 = j from by ring] at h3
        have hpar' : ((N : ℤ) - 5 * j) % 2 ≠ 0 := hpar
        simp only [pentExp5H, schurBottomH] at *
        omega
      unfold schurResidualH schurTermHZ' schurCarryH
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next, hsign,
          show q ^ (pentExp5H (j + 1) + (schurBottomH N j - 1).toNat)
            = q ^ pentExp5H j * q ^ ((N : ℤ) + 2 - schurBottomH N j).toNat
            from by rw [← hexp]; exact pow_add q _ _]
      have hres := gBz_odd_residual q (N + 1) (schurBottomH N j)
      rw [show ((N + 1 : ℕ) : ℤ) + 1 - schurBottomH N j
            = (N : ℤ) + 2 - schurBottomH N j from by push_cast; ring] at hres
      simp only [show N + 2 + 1 = N + 3 from rfl,
        show N + 1 + 1 = N + 2 from rfl] at hres ⊢
      linear_combination ((-1 : ℂ) ^ j * q ^ pentExp5H j) * hres

private lemma schurCarryH_left_zero (q : ℂ) (N : ℕ) :
    schurCarryH q N (-(N : ℤ) - 3) = 0 := by
  unfold schurCarryH
  by_cases h : ((N : ℤ) - 5 * (-(N : ℤ) - 3)) % 2 = 0
  · rw [if_pos h,
        gBz_gt q (N + 1) (schurBottomH N (-(N : ℤ) - 3) + 1)
          (by unfold schurBottomH; push_cast; omega)]
    ring
  · rw [if_neg h]

private lemma schurCarryH_right_zero (q : ℂ) (N : ℕ) :
    schurCarryH q N ((N : ℤ) + 4) = 0 := by
  unfold schurCarryH
  by_cases h : ((N : ℤ) - 5 * ((N : ℤ) + 4)) % 2 = 0
  · rw [if_pos h,
        gBz_neg q (N + 1) (schurBottomH N ((N : ℤ) + 4) + 1)
          (by unfold schurBottomH; omega)]
    ring
  · rw [if_neg h]

private lemma schurResidualH_sum_zero (q : ℂ) (N : ℕ) :
    ∑ j ∈ bigJH N, schurResidualH q N j = 0 := by
  rw [Finset.sum_congr rfl (fun j _ => schurResidualH_eq_carry_sub q N j)]
  have ha : -(↑N : ℤ) - 3 + ((2 * N + 7 : ℕ) : ℤ) - 1 = (↑N : ℤ) + 3 := by
    push_cast; ring
  have hr : -(↑N : ℤ) - 3 + ((2 * N + 7 : ℕ) : ℤ) = (↑N : ℤ) + 4 := by
    push_cast; ring
  have htel := sumIcc_sub_telescope (fun j => schurCarryH q N j)
    (-(↑N : ℤ) - 3) (2 * N + 7)
  rw [ha] at htel
  rw [bigJH, htel, hr, schurCarryH_left_zero, schurCarryH_right_zero]
  ring

/-- **Schur's second finite identity recurrence** (UNCONDITIONAL):
`schurRHSH` satisfies `e_{N+2} = e_{N+1} + q^{N+2}·e_N`. -/
theorem schurRHSH_recurrence (q : ℂ) (N : ℕ) :
    schurRHSH q (N + 2) =
      schurRHSH q (N + 1) + q ^ (N + 2) * schurRHSH q N := by
  have h := schurResidualH_sum_zero q N
  have hsum : ∑ j ∈ bigJH N, schurResidualH q N j
      = (∑ j ∈ bigJH N, schurTermHZ' q (N + 2) j)
        - (∑ j ∈ bigJH N, schurTermHZ' q (N + 1) j)
        - q ^ (N + 2) * ∑ j ∈ bigJH N, schurTermHZ' q N j := by
    simp only [schurResidualH, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum,
      ← schurRHSH_common_range q N (N + 2) (by omega) (by omega),
      ← schurRHSH_common_range q N (N + 1) (by omega) (by omega),
      ← schurRHSH_common_range q N N (by omega) (by omega)] at h
  linear_combination h

/-- **Finite second Rogers-Ramanujan / Schur identity** (unconditional):
`rrPolyH q N = schurRHSH q N`. -/
theorem rrPolyH_eq_schurRHSH (q : ℂ) (N : ℕ) :
    rrPolyH q N = schurRHSH q N :=
  rrPolyH_eq_schurRHSH_of_recurrence q (fun N => schurRHSH_recurrence q N) N

/-- **Finite second Rogers-Ramanujan / Schur identity** (LHS = RHS,
unconditional): `∑_n q^(n²+n)·[N-n choose n]_q
= ∑_j (-1)^j q^(j(5j+3)/2)·[N+1 choose ⌊(N-5j)/2⌋]_q`. -/
theorem schurSumH_eq_schurRHSH (q : ℂ) (N : ℕ) :
    schurSumH q N = schurRHSH q N := by
  rw [← rrPolyH_eq_schurSumH q N, rrPolyH_eq_schurRHSH q N]

end Complex

end Ch07
end PartII
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Rogers-Ramanujan Step 5 (Tannery limit, LHS)

Takes the unconditional finite Schur identity `schurSum q N = schurRHS q N`
(proved in `Chapter07_RRStep1`) to the limit `N → ∞`.

LHS pointwise limit (this file, complete, no analytic gap):
`q^(n²)·[N-n choose n]_q → rrJTerm 1 q n` as `N → ∞`, from the proven
`tendsto_gaussianBinom_sub`.

The full Tannery step (dominated convergence: `schurSum q N → rrJInf 1 q`)
needs a uniform `q`-binomial bound; that analytic core is tracked in
`docs/RR_step1_schur.md` (RR Step 5 dispatch) and added once complete.
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Complex

open Filter Topology

/-- **RR Step 5, LHS pointwise limit**: the `n`-th Schur LHS term tends to
the `n`-th Rogers-Ramanujan series term. Immediate from the proven
`tendsto_gaussianBinom_sub` (`[N-n choose n]_q → 1/(q;q)_n`). -/
theorem tendsto_schurTerm_rrJTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => q ^ (n ^ 2) * gaussianBinom q (N - n) n) atTop
      (𝓝 (rrJTerm 1 q n)) := by
  have hval : q ^ (n ^ 2) * (1 / qPochhammer q n) = rrJTerm 1 q n := by
    rw [rrJTerm_eq, one_pow, one_mul, show n * n = n ^ 2 from by ring]
    ring
  have hlim :
      Tendsto (fun N : ℕ => q ^ (n ^ 2) * gaussianBinom q (N - n) n) atTop
        (𝓝 (q ^ (n ^ 2) * (1 / qPochhammer q n))) :=
    tendsto_const_nhds.mul (tendsto_gaussianBinom_sub q hq n)
  rwa [hval] at hlim

/-! ### Uniform `q`-binomial bound (ChatGPT crude-bound strategy)

`‖gaussianBinom q (N-n) n‖ ≤ (2/(1-‖q‖))^n` for `2n ≤ N`, `‖q‖<1`,
via the `q`-Pochhammer ratio identity + per-factor norm bounds. -/

/-- Lower bound: `(1-‖q‖)^n ≤ ‖(q;q)_n‖`. -/
private theorem qPochhammer_norm_lower (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ n : ℕ, (1 - ‖q‖) ^ n ≤ ‖qPochhammer q n‖
  | 0 => by simp
  | n + 1 => by
      have ih := qPochhammer_norm_lower q hq n
      have h1q : (0 : ℝ) ≤ 1 - ‖q‖ := by linarith
      have hqle : ‖q‖ ≤ 1 := le_of_lt hq
      have hqpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
        rw [pow_succ]
        nlinarith [pow_le_one₀ (norm_nonneg q) hqle (n := n), norm_nonneg q]
      have hfac : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
        have h1 : 1 - ‖q ^ (n + 1)‖ ≤ ‖1 - q ^ (n + 1)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
          simpa using this
        rw [norm_pow] at h1
        linarith
      calc (1 - ‖q‖) ^ (n + 1)
          = (1 - ‖q‖) ^ n * (1 - ‖q‖) := by rw [pow_succ]
        _ ≤ ‖qPochhammer q n‖ * ‖1 - q ^ (n + 1)‖ :=
            mul_le_mul ih hfac h1q (le_trans (by positivity) ih)
        _ = ‖qPochhammer q (n + 1)‖ := by rw [qPochhammer_succ, norm_mul]

/-- Extension: `‖(q;q)_{m+k}‖ ≤ ‖(q;q)_m‖ · 2^k` (each extra factor `≤ 2`). -/
private theorem qPochhammer_norm_extend (q : ℂ) (hq : ‖q‖ ≤ 1) (m : ℕ) :
    ∀ k : ℕ, ‖qPochhammer q (m + k)‖ ≤ ‖qPochhammer q m‖ * 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := qPochhammer_norm_extend q hq m k
      have hmk : m + (k + 1) = (m + k) + 1 := by omega
      have hb : ‖1 - q ^ ((m + k) + 1)‖ ≤ 2 := by
        calc ‖1 - q ^ ((m + k) + 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖q ^ ((m + k) + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              have hq1 : ‖q ^ ((m + k) + 1)‖ ≤ 1 := by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
              simpa using hq1
          _ = 2 := by norm_num
      have hstep : ‖qPochhammer q (m + (k + 1))‖
          ≤ ‖qPochhammer q (m + k)‖ * 2 := by
        rw [hmk, qPochhammer_succ, norm_mul]
        exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      calc ‖qPochhammer q (m + (k + 1))‖
          ≤ ‖qPochhammer q (m + k)‖ * 2 := hstep
        _ ≤ ‖qPochhammer q m‖ * 2 ^ k * 2 :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = ‖qPochhammer q m‖ * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- **RR Step 5 uniform bound**: `‖[N-n choose n]_q‖ ≤ (2/(1-‖q‖))^n`
for `2n ≤ N` (the `n²`-decay of `‖q‖^{n²}` then beats this for Tannery). -/
theorem gaussianBinom_norm_le (q : ℂ) (hq : ‖q‖ < 1) (n N : ℕ)
    (hN : 2 * n ≤ N) :
    ‖gaussianBinom q (N - n) n‖ ≤ (2 / (1 - ‖q‖)) ^ n := by
  have hqle : ‖q‖ ≤ 1 := le_of_lt hq
  have h1q : (0 : ℝ) < 1 - ‖q‖ := by linarith
  have hnle : n ≤ N - n := by omega
  have hid := PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q (N - n) n hnle
  have hsub : (N - n) - n = N - 2 * n := by omega
  rw [hsub] at hid
  have hpn_ne : qPochhammer q n ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq n
  have hp2_ne : qPochhammer q (N - 2 * n) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq (N - 2 * n)
  have hgb : gaussianBinom q (N - n) n
      = qPochhammer q (N - n)
        / (qPochhammer q n * qPochhammer q (N - 2 * n)) := by
    rw [eq_div_iff (mul_ne_zero hpn_ne hp2_ne)]
    linear_combination hid
  have hpn_pos : 0 < ‖qPochhammer q n‖ := norm_pos_iff.mpr hpn_ne
  have hp2_pos : 0 < ‖qPochhammer q (N - 2 * n)‖ := norm_pos_iff.mpr hp2_ne
  have hNn : N - n = (N - 2 * n) + n := by omega
  have hnum : ‖qPochhammer q (N - n)‖
      ≤ ‖qPochhammer q (N - 2 * n)‖ * 2 ^ n := by
    rw [hNn]; exact qPochhammer_norm_extend q hqle (N - 2 * n) n
  have hden : (1 - ‖q‖) ^ n ≤ ‖qPochhammer q n‖ := qPochhammer_norm_lower q hq n
  have h1qn : (0 : ℝ) < (1 - ‖q‖) ^ n := by positivity
  rw [hgb, norm_div, norm_mul, div_le_iff₀ (by positivity), div_pow]
  -- ‖qPoch(N-n)‖ ≤ 2^n/(1-‖q‖)^n · (‖qPoch n‖·‖qPoch(N-2n)‖)
  have hstep1 : ‖qPochhammer q (N - n)‖
      ≤ ‖qPochhammer q (N - 2 * n)‖ * 2 ^ n := hnum
  have hstep2 : ‖qPochhammer q (N - 2 * n)‖ * 2 ^ n
      ≤ 2 ^ n / (1 - ‖q‖) ^ n
        * (‖qPochhammer q n‖ * ‖qPochhammer q (N - 2 * n)‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1qn]
    have hfac : (1 - ‖q‖) ^ n * ‖qPochhammer q (N - 2 * n)‖
        ≤ ‖qPochhammer q n‖ * ‖qPochhammer q (N - 2 * n)‖ :=
      mul_le_mul_of_nonneg_right hden (le_of_lt hp2_pos)
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n, hp2_pos, hfac]
  linarith [hstep1, hstep2]

/-! ### RR Step 5 — Tannery limit (LHS) -/

/-- **RR Step 5 LHS**: `schurSum q N → rrJInf 1 q` as `N → ∞`, by Tannery's
theorem (dominated convergence) with the pointwise limit
`tendsto_schurTerm_rrJTerm` and the uniform bound `gaussianBinom_norm_le`. -/
theorem tendsto_schurSum_rrJInf (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => schurSum q N) atTop (𝓝 (rrJInf 1 q)) := by
  have h1q : (0 : ℝ) < 1 - ‖q‖ := by linarith
  set D : ℝ := 2 / (1 - ‖q‖) with hD
  set bnd : ℕ → ℝ := fun n => ‖q‖ ^ (n ^ 2) * D ^ n with hbnd
  have hsum : Summable bnd := by
    have hqtend : Tendsto (fun n : ℕ => D * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, D * ‖q‖ ^ n < 1 / 2 :=
      (hqtend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    have hgeom : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.of_norm_bounded_eventually_nat ?_
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hb : D * ‖q‖ ^ n < 1 / 2 := hN₀ n hn
    have hnn : (0 : ℝ) ≤ ‖q‖ ^ (n ^ 2) * D ^ n := by positivity
    rw [hbnd, Real.norm_of_nonneg hnn]
    calc ‖q‖ ^ (n ^ 2) * D ^ n
        = (‖q‖ ^ n) ^ n * D ^ n := by rw [show n ^ 2 = n * n from by ring, pow_mul]
      _ = (D * ‖q‖ ^ n) ^ n := by rw [mul_pow]; ring_nf
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) (le_of_lt hb) n
  have hpt : ∀ n : ℕ,
      Tendsto (fun N : ℕ => q ^ (n ^ 2) * gaussianBinom q (N - n) n) atTop
        (𝓝 (rrJTerm 1 q n)) := fun n => tendsto_schurTerm_rrJTerm q hq n
  have hbound : ∀ᶠ N in (atTop : Filter ℕ), ∀ n : ℕ,
      ‖q ^ (n ^ 2) * gaussianBinom q (N - n) n‖ ≤ bnd n := by
    rw [Filter.eventually_atTop]
    refine ⟨0, fun N _ n => ?_⟩
    rw [norm_mul, norm_pow, hbnd]
    by_cases hNn : 2 * n ≤ N
    · calc ‖q‖ ^ (n ^ 2) * ‖gaussianBinom q (N - n) n‖
          ≤ ‖q‖ ^ (n ^ 2) * (2 / (1 - ‖q‖)) ^ n :=
            mul_le_mul_of_nonneg_left (gaussianBinom_norm_le q hq n N hNn)
              (by positivity)
        _ = ‖q‖ ^ (n ^ 2) * D ^ n := by rw [hD]
    · have hz : gaussianBinom q (N - n) n = 0 :=
        PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
      rw [hz, norm_zero, mul_zero]
      positivity
  have htan := tendsto_tsum_of_dominated_convergence hsum hpt hbound
  have hfun : (fun N : ℕ => ∑' n : ℕ, q ^ (n ^ 2) * gaussianBinom q (N - n) n)
      = fun N : ℕ => schurSum q N :=
    funext fun N => (schurSum_eq_tsum q N).symm
  rw [hfun] at htan
  exact htan

/-! ### RR Step 5 — RHS per-`j` central-Gaussian limit -/

/-- `schurBottom N j → ∞` as `N → ∞` (fixed `j`). -/
private theorem tendsto_schurBottom_atTop (j : ℤ) :
    Tendsto (fun N : ℕ => schurBottom N j) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 5 * j.natAbs + 10, fun N hN => ?_⟩
  unfold schurBottom
  have hge : ¬ ((N : ℤ) - 5 * j < 0) := by
    have hj : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
    omega
  rw [if_neg hge]
  omega

/-- `N - schurBottom N j → ∞` as `N → ∞` (fixed `j`). -/
private theorem tendsto_sub_schurBottom_atTop (j : ℤ) :
    Tendsto (fun N : ℕ => N - schurBottom N j) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 5 * j.natAbs + 10, fun N hN => ?_⟩
  unfold schurBottom
  have hge : ¬ ((N : ℤ) - 5 * j < 0) := by
    have hj : -(j.natAbs : ℤ) ≤ j := by omega
    omega
  rw [if_neg hge]
  omega

/-- **RR Step 5 RHS per-`j` limit**: the central Gaussian
`[N choose ⌊(N-5j)/2⌋]_q → 1/(q;q)_∞` as `N → ∞`. -/
theorem tendsto_gaussianBinom_center_schurBottom (q : ℂ) (hq : ‖q‖ < 1)
    (j : ℤ) :
    Tendsto (fun N : ℕ => gaussianBinom q N (schurBottom N j)) atTop
      (𝓝 (1 / PartI.Ch04.eulerPentagonalInfiniteProduct q)) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have h_target : (1 : ℂ) / E = E / (E * E) := by field_simp
  rw [h_target]
  have h_main : Tendsto (fun N : ℕ => qPochhammer q N) atTop (𝓝 E) :=
    PartI.Ch04.tendsto_eulerPentagonalProductTrunc q hq
  have h_num : Tendsto (fun N : ℕ => qPochhammer q N) atTop (𝓝 E) := h_main
  have h_sb : Tendsto (fun N : ℕ => qPochhammer q (schurBottom N j)) atTop (𝓝 E) :=
    h_main.comp (tendsto_schurBottom_atTop j)
  have h_rest :
      Tendsto (fun N : ℕ => qPochhammer q (N - schurBottom N j)) atTop (𝓝 E) :=
    h_main.comp (tendsto_sub_schurBottom_atTop j)
  have h_den :
      Tendsto (fun N : ℕ =>
        qPochhammer q (schurBottom N j) * qPochhammer q (N - schurBottom N j))
        atTop (𝓝 (E * E)) := h_sb.mul h_rest
  have h_ratio :
      Tendsto (fun N : ℕ =>
        qPochhammer q N
          / (qPochhammer q (schurBottom N j) * qPochhammer q (N - schurBottom N j)))
        atTop (𝓝 (E / (E * E))) :=
    h_num.div h_den (mul_ne_zero hE_ne hE_ne)
  refine h_ratio.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr
    ⟨5 * j.natAbs + 1, fun N hN => hN⟩] with N hN
  have hjle : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  have hjge : -(j.natAbs : ℤ) ≤ j := by omega
  have hsble : schurBottom N j ≤ N := by
    unfold schurBottom
    have hge : ¬ ((N : ℤ) - 5 * j < 0) := by omega
    rw [if_neg hge]; omega
  have hclosed :=
    PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q N (schurBottom N j) hsble
  have hsb_ne : qPochhammer q (schurBottom N j) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq (schurBottom N j)
  have hrest_ne : qPochhammer q (N - schurBottom N j) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq (N - schurBottom N j)
  rw [div_eq_iff (mul_ne_zero hsb_ne hrest_ne)]
  linear_combination -hclosed

/-! ### RR Step 5 RHS — uniform q-Pochhammer norm bounds

`‖(q;q)_n‖` converges to `‖(q;q)_∞‖ ≠ 0`, hence is uniformly bounded
above and below by a positive constant (eventually-bound + finite
prefix). No infinite-product machinery needed. -/

private theorem qPochhammer_norm_uniform (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ Blo Bup : ℝ, 0 < Blo ∧ ∀ n : ℕ,
      Blo ≤ ‖qPochhammer q n‖ ∧ ‖qPochhammer q n‖ ≤ Bup := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have hEpos : 0 < ‖E‖ := norm_pos_iff.mpr hE_ne
  have h_tend : Tendsto (fun n : ℕ => ‖qPochhammer q n‖) atTop (𝓝 ‖E‖) :=
    (PartI.Ch04.tendsto_eulerPentagonalProductTrunc q hq).norm
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀,
      ‖E‖ / 2 < ‖qPochhammer q n‖ ∧ ‖qPochhammer q n‖ < ‖E‖ + 1 := by
    have h1 := h_tend.eventually (eventually_gt_nhds (by linarith : ‖E‖ / 2 < ‖E‖))
    have h2 := h_tend.eventually (eventually_lt_nhds (by linarith : ‖E‖ < ‖E‖ + 1))
    exact (h1.and h2).exists_forall_of_atTop
  have hpos : ∀ n : ℕ, 0 < ‖qPochhammer q n‖ := fun n =>
    norm_pos_iff.mpr (qPochhammer_ne_zero_of_norm_lt_one q hq n)
  set S := Finset.range (N₀ + 1) with hS
  have hSne : S.Nonempty := Finset.nonempty_range_add_one
  set m := S.inf' hSne (fun n => ‖qPochhammer q n‖) with hm
  set M := S.sup' hSne (fun n => ‖qPochhammer q n‖) with hMdef
  have hm_pos : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]
    exact fun n _ => hpos n
  refine ⟨min (‖E‖ / 2) m, max (‖E‖ + 1) M, lt_min (by linarith) hm_pos,
          fun n => ?_⟩
  by_cases hn : n ≤ N₀
  · have hnS : n ∈ S := Finset.mem_range.mpr (by omega)
    constructor
    · exact le_trans (min_le_right _ _)
        (Finset.inf'_le (fun n => ‖qPochhammer q n‖) hnS)
    · exact le_trans (Finset.le_sup' (fun n => ‖qPochhammer q n‖) hnS)
        (le_max_right _ _)
  · have hge : n ≥ N₀ := by omega
    have hb := hN₀ n hge
    constructor
    · exact le_trans (min_le_left _ _) (le_of_lt hb.1)
    · exact le_trans (le_of_lt hb.2) (le_max_left _ _)

/-- **RR Step 5 RHS uniform central bound**: `‖[N choose k]_q‖ ≤ Bup/Blo²`
uniformly in `N, k` (for `k ≤ N`), `‖q‖<1`. -/
theorem gaussianBinom_norm_le_uniform (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, k ≤ N → ‖gaussianBinom q N k‖ ≤ C := by
  obtain ⟨Blo, Bup, hBlo, hbnd⟩ := qPochhammer_norm_uniform q hq
  have hBup : 0 ≤ Bup :=
    le_trans (le_of_lt hBlo) (le_trans (hbnd 0).1 (hbnd 0).2)
  refine ⟨Bup / (Blo * Blo), by positivity, fun N k hk => ?_⟩
  have hid := PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q N k hk
  have hk_ne : qPochhammer q k ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq k
  have hNk_ne : qPochhammer q (N - k) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq (N - k)
  have hgb : gaussianBinom q N k
      = qPochhammer q N / (qPochhammer q k * qPochhammer q (N - k)) := by
    rw [eq_div_iff (mul_ne_zero hk_ne hNk_ne)]
    linear_combination hid
  rw [hgb, norm_div, norm_mul]
  rw [div_le_iff₀ (by positivity)]
  have hN := (hbnd N).2
  have hk2 := (hbnd k).1
  have hNk2 := (hbnd (N - k)).1
  have hk2' := (hbnd k).2
  have hNk2' := (hbnd (N - k)).2
  have e1 : 0 < ‖qPochhammer q k‖ := lt_of_lt_of_le hBlo hk2
  have e2 : 0 < ‖qPochhammer q (N - k)‖ := lt_of_lt_of_le hBlo hNk2
  -- ‖qPoch N‖ ≤ Bup ≤ (Bup/Blo²)·(‖qPoch k‖·‖qPoch(N-k)‖) since ‖·‖≥Blo
  have hprod : Blo * Blo ≤ ‖qPochhammer q k‖ * ‖qPochhammer q (N - k)‖ :=
    mul_le_mul hk2 hNk2 (le_of_lt hBlo) (le_of_lt e1)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [hN, hprod, hBup, mul_pos e1 e2, hBlo]

/-! ### RR Step 5 RHS — theta ℤ-summability (recipe step A)

`∑_{j:ℤ} ‖q‖^{pentExp5 j}` converges: `pentExp5 j = j(5j+1)/2 ≥ |j|`,
so each one-sided tail is dominated by the geometric `‖q‖^n`. -/

private theorem summable_norm_pentExp5 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun j : ℤ => ‖q‖ ^ pentExp5 j) := by
  have hq0 : (0 : ℝ) ≤ ‖q‖ := norm_nonneg q
  have hgeo : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one hq0 hq
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeo,
          Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeo⟩
  · have key : n ≤ pentExp5 (n : ℤ) := by
      simp only [pentExp5]
      have hd := two_dvd_j_5j_add_one (n : ℤ)
      have hp : 2 * (n : ℤ) ≤ (n : ℤ) * (5 * (n : ℤ) + 1) := by
        nlinarith [sq_nonneg (n : ℤ), Int.natCast_nonneg n]
      omega
    exact pow_le_pow_of_le_one hq0 (le_of_lt hq) key
  · have key : n ≤ pentExp5 (-(n : ℤ)) := by
      simp only [pentExp5]
      have hd := two_dvd_j_5j_add_one (-(n : ℤ))
      have hp : 2 * (n : ℤ) ≤ (-(n : ℤ)) * (5 * (-(n : ℤ)) + 1) := by
        nlinarith [sq_nonneg (n : ℤ), Int.natCast_nonneg n]
      omega
    exact pow_le_pow_of_le_one hq0 (le_of_lt hq) key

/-- **RR Step 5 RHS step B**: `schurRHS q N` as a ℤ-`tsum` (finite
support — the central Gaussian vanishes outside the `Icc`). -/
theorem schurRHS_eq_tsum (q : ℂ) (N : ℕ) :
    schurRHS q N
      = ∑' j : ℤ,
          (-1 : ℂ) ^ j * q ^ pentExp5 j * gaussianBinom q N (schurBottom N j) := by
  rw [schurRHS]
  refine (tsum_eq_sum ?_).symm
  intro j hj
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  have hz : gaussianBinom q N (schurBottom N j) = 0 := by
    apply PartI.Ch03.gaussianBinom_eq_zero_of_lt q
    unfold schurBottom
    rcases hj with hlt | hgt
    · rw [if_neg (by omega : ¬ ((N : ℤ) - 5 * j < 0))]; omega
    · rw [if_pos (by omega : (N : ℤ) - 5 * j < 0)]; omega
  rw [hz, mul_zero]

/-- **RR Step 5 RHS step C — ℤ-Tannery**: `schurRHS q N → (∑'_j (-1)^j
q^{j(5j+1)/2}) / (q;q)_∞` as `N → ∞`. -/
theorem tendsto_schurRHS (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => schurRHS q N) atTop
      (𝓝 ((∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5 j)
            / PartI.Ch04.eulerPentagonalInfiniteProduct q)) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  obtain ⟨C, _hC0, hCbnd⟩ := gaussianBinom_norm_le_uniform q hq
  set bnd : ℤ → ℝ := fun j => ‖q‖ ^ pentExp5 j * C with hbnd
  have hsum : Summable bnd := (summable_norm_pentExp5 q hq).mul_right C
  have hpt : ∀ j : ℤ,
      Tendsto (fun N : ℕ =>
          (-1 : ℂ) ^ j * q ^ pentExp5 j * gaussianBinom q N (schurBottom N j))
        atTop (𝓝 ((-1 : ℂ) ^ j * q ^ pentExp5 j * (1 / E))) := fun j =>
    tendsto_const_nhds.mul (tendsto_gaussianBinom_center_schurBottom q hq j)
  have hbound : ∀ᶠ N in (atTop : Filter ℕ), ∀ j : ℤ,
      ‖(-1 : ℂ) ^ j * q ^ pentExp5 j * gaussianBinom q N (schurBottom N j)‖
        ≤ bnd j := by
    rw [Filter.eventually_atTop]
    refine ⟨0, fun N _ j => ?_⟩
    simp only [hbnd, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one,
               one_zpow, one_mul]
    by_cases hsb : schurBottom N j ≤ N
    · exact mul_le_mul_of_nonneg_left (hCbnd N (schurBottom N j) hsb)
        (by positivity)
    · have hz : gaussianBinom q N (schurBottom N j) = 0 :=
        PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
      rw [hz, norm_zero, mul_zero]
      positivity
  have htan := tendsto_tsum_of_dominated_convergence hsum hpt hbound
  have hL : (fun N : ℕ => ∑' j : ℤ,
        (-1 : ℂ) ^ j * q ^ pentExp5 j * gaussianBinom q N (schurBottom N j))
      = fun N : ℕ => schurRHS q N :=
    funext fun N => (schurRHS_eq_tsum q N).symm
  rw [hL] at htan
  have hR : (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5 j * (1 / E))
      = (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5 j) / E := by
    rw [tsum_mul_right, mul_one_div]
  rw [hR] at htan
  exact htan

/-! ### RR Step 5 step D — final assembly (Rogers-Ramanujan first identity) -/

/-- **Step 1 of the Rogers-Ramanujan proof (h_step1), now UNCONDITIONAL)**:
`rrJInf 1 q · (q;q)_∞ = ∑'_{j:ℤ} (-1)^j q^{j(5j+1)/2}`. Obtained by
equating the limits of the equal sequences `schurSum = schurRHS`. -/
theorem rrJInf_one_mul_eulerPentagonal_eq (q : ℂ) (hq : ‖q‖ < 1) :
    rrJInf 1 q * PartI.Ch04.eulerPentagonalInfiniteProduct q
      = ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have heq : (fun N : ℕ => schurSum q N) = fun N : ℕ => schurRHS q N :=
    funext (schurSum_eq_schurRHS q)
  have hL := tendsto_schurSum_rrJInf q hq
  rw [heq] at hL
  have hR := tendsto_schurRHS q hq
  have hlim : rrJInf 1 q
      = (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5 j) / E :=
    tendsto_nhds_unique hL hR
  have hpe : (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5 j)
      = ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2) := by
    refine tsum_congr fun j => ?_
    congr 1
    simp only [pentExp5]
    rw [← zpow_natCast, Int.toNat_of_nonneg (pent_int_nonneg j)]
  rw [hpe] at hlim
  rw [hlim]
  exact div_mul_cancel₀ _ hE_ne

/-- **Rogers-Ramanujan first identity** (unconditional, `‖q‖<1`, `q≠0`):
`G(q) · (q;q^5)_∞ · (q^4;q^5)_∞ = 1`. Discharges the `h_step1`
hypothesis of `rogersRamanujan_first_given_step1` with the now-proven
`rrJInf_one_mul_eulerPentagonal_eq`. -/
theorem rogersRamanujan_first (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0) :
    rrJInf 1 q * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 1 n)
      * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 4 n) = 1 :=
  rogersRamanujan_first_given_step1 q hq hq_ne
    (rrJInf_one_mul_eulerPentagonal_eq q hq)

end Complex

end Ch07
end PartII
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Rogers-Ramanujan SECOND identity, Step 5 (Tannery limit, LHS)

H-type mirror of `Chapter07_RRStep5` (the G/first-identity LHS limit).
Takes the finite H-Schur LHS `schurSumH q N = ∑_{n} q^{n²+n}·[N-n choose n]_q`
(proved `= rrPolyH q N` in `Chapter07_RRStep1H`) to the limit `N → ∞`:

`schurSumH q N → rrJInf q q` (the `a=q` Rogers-Ramanujan series).

No analytic gap and **no bottom-index convention** is needed here — this is
the LHS half, a pure mirror of the proven G-side, dominated by the *same*
`gaussianBinom_norm_le` uniform bound (the extra `‖q‖^n` factor only helps).
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Complex

open Filter Topology

/-- **RR Step 5 (H), LHS pointwise limit**: the `n`-th H-Schur LHS term tends
to the `n`-th `a=q` Rogers-Ramanujan series term. Immediate from the proven
`tendsto_gaussianBinom_sub` (`[N-n choose n]_q → 1/(q;q)_n`). -/
theorem tendsto_schurTermH_rrJTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) atTop
      (𝓝 (rrJTerm q q n)) := by
  have hval : q ^ (n ^ 2 + n) * (1 / qPochhammer q n) = rrJTerm q q n := by
    rw [rrJTerm_eq, show n * n = n ^ 2 from by ring, pow_add]
    ring
  have hlim :
      Tendsto (fun N : ℕ => q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) atTop
        (𝓝 (q ^ (n ^ 2 + n) * (1 / qPochhammer q n))) :=
    tendsto_const_nhds.mul (tendsto_gaussianBinom_sub q hq n)
  rwa [hval] at hlim

/-- **RR Step 5 (H), LHS**: `schurSumH q N → rrJInf q q` as `N → ∞`, by
Tannery's theorem (dominated convergence) with the pointwise limit
`tendsto_schurTermH_rrJTerm` and the uniform bound `gaussianBinom_norm_le`
(reused verbatim from the G-side; the extra `q^n` factor only sharpens it). -/
theorem tendsto_schurSumH_rrJInf (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => schurSumH q N) atTop (𝓝 (rrJInf q q)) := by
  have h1q : (0 : ℝ) < 1 - ‖q‖ := by linarith
  have hqle : ‖q‖ ≤ 1 := le_of_lt hq
  set D : ℝ := 2 / (1 - ‖q‖) with hD
  set bnd : ℕ → ℝ := fun n => ‖q‖ ^ (n ^ 2) * D ^ n with hbnd
  have hsum : Summable bnd := by
    have hqtend : Tendsto (fun n : ℕ => D * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, D * ‖q‖ ^ n < 1 / 2 :=
      (hqtend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    have hgeom : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.of_norm_bounded_eventually_nat ?_
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hb : D * ‖q‖ ^ n < 1 / 2 := hN₀ n hn
    have hnn : (0 : ℝ) ≤ ‖q‖ ^ (n ^ 2) * D ^ n := by positivity
    rw [hbnd, Real.norm_of_nonneg hnn]
    calc ‖q‖ ^ (n ^ 2) * D ^ n
        = (‖q‖ ^ n) ^ n * D ^ n := by rw [show n ^ 2 = n * n from by ring, pow_mul]
      _ = (D * ‖q‖ ^ n) ^ n := by rw [mul_pow]; ring_nf
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) (le_of_lt hb) n
  have hpt : ∀ n : ℕ,
      Tendsto (fun N : ℕ => q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n) atTop
        (𝓝 (rrJTerm q q n)) := fun n => tendsto_schurTermH_rrJTerm q hq n
  have hbound : ∀ᶠ N in (atTop : Filter ℕ), ∀ n : ℕ,
      ‖q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n‖ ≤ bnd n := by
    rw [Filter.eventually_atTop]
    refine ⟨0, fun N _ n => ?_⟩
    rw [norm_mul, norm_pow, hbnd]
    have hqpow_le : ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) := by
      rw [pow_add]
      calc ‖q‖ ^ (n ^ 2) * ‖q‖ ^ n
          ≤ ‖q‖ ^ (n ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg q) hqle) (by positivity)
        _ = ‖q‖ ^ (n ^ 2) := by ring
    by_cases hNn : 2 * n ≤ N
    · calc ‖q‖ ^ (n ^ 2 + n) * ‖gaussianBinom q (N - n) n‖
          ≤ ‖q‖ ^ (n ^ 2) * ‖gaussianBinom q (N - n) n‖ :=
            mul_le_mul_of_nonneg_right hqpow_le (norm_nonneg _)
        _ ≤ ‖q‖ ^ (n ^ 2) * (2 / (1 - ‖q‖)) ^ n :=
            mul_le_mul_of_nonneg_left (gaussianBinom_norm_le q hq n N hNn)
              (by positivity)
        _ = ‖q‖ ^ (n ^ 2) * D ^ n := by rw [hD]
    · have hz : gaussianBinom q (N - n) n = 0 :=
        PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
      rw [hz, norm_zero, mul_zero]
      positivity
  have htan := tendsto_tsum_of_dominated_convergence hsum hpt hbound
  have hfun : (fun N : ℕ => ∑' n : ℕ, q ^ (n ^ 2 + n) * gaussianBinom q (N - n) n)
      = fun N : ℕ => schurSumH q N :=
    funext fun N => (schurSumH_eq_tsum q N).symm
  rw [hfun] at htan
  exact htan

/-! ### RR Step 5 (H) RHS — ℤ-Tannery (mirror of G-side, top index `N+1`)

`schurRHSH q N = Σ_j (-1)^j q^{pentExp5H j} gBz q (N+1) (schurBottomH N j)`.
The per-`j` central limit `[N+1 choose ⌊(N-5j)/2⌋]_q → 1/(q;q)_∞` is the
same `1/E` as the G-side (TOP `N+1` vs `N` gives the same limit since
`(q;q)_{N+1} → E` too). -/

private theorem tendsto_schurBottomHN_atTop (j : ℤ) :
    Tendsto (fun N : ℕ => (schurBottomH N j).toNat) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 5 * j.natAbs + 10, fun N hN => ?_⟩
  unfold schurBottomH
  have hj : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  omega

private theorem tendsto_sub_schurBottomHN_atTop (j : ℤ) :
    Tendsto (fun N : ℕ => (N + 1) - (schurBottomH N j).toNat) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 5 * j.natAbs + 10, fun N hN => ?_⟩
  unfold schurBottomH
  have hj : -(j.natAbs : ℤ) ≤ j := by
    have := Int.le_natAbs (a := j); omega
  omega

/-- **RR Step 5 (H) RHS per-`j` limit**: the central Gaussian
`[N+1 choose ⌊(N-5j)/2⌋]_q → 1/(q;q)_∞` as `N → ∞`. -/
theorem tendsto_gBz_center_schurBottomH (q : ℂ) (hq : ‖q‖ < 1) (j : ℤ) :
    Tendsto (fun N : ℕ => gBz q (N + 1) (schurBottomH N j)) atTop
      (𝓝 (1 / PartI.Ch04.eulerPentagonalInfiniteProduct q)) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have h_target : (1 : ℂ) / E = E / (E * E) := by field_simp
  rw [h_target]
  have h_main : Tendsto (fun N : ℕ => qPochhammer q N) atTop (𝓝 E) :=
    PartI.Ch04.tendsto_eulerPentagonalProductTrunc q hq
  have h_numN1 : Tendsto (fun N : ℕ => qPochhammer q (N + 1)) atTop (𝓝 E) :=
    h_main.comp (Filter.tendsto_add_atTop_nat 1)
  have h_sb : Tendsto
      (fun N : ℕ => qPochhammer q ((schurBottomH N j).toNat)) atTop (𝓝 E) :=
    h_main.comp (tendsto_schurBottomHN_atTop j)
  have h_rest : Tendsto
      (fun N : ℕ => qPochhammer q ((N + 1) - (schurBottomH N j).toNat))
      atTop (𝓝 E) :=
    h_main.comp (tendsto_sub_schurBottomHN_atTop j)
  have h_den : Tendsto
      (fun N : ℕ => qPochhammer q ((schurBottomH N j).toNat)
        * qPochhammer q ((N + 1) - (schurBottomH N j).toNat))
      atTop (𝓝 (E * E)) := h_sb.mul h_rest
  have h_ratio : Tendsto
      (fun N : ℕ => qPochhammer q (N + 1)
        / (qPochhammer q ((schurBottomH N j).toNat)
            * qPochhammer q ((N + 1) - (schurBottomH N j).toNat)))
      atTop (𝓝 (E / (E * E))) :=
    h_numN1.div h_den (mul_ne_zero hE_ne hE_ne)
  refine h_ratio.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr
    ⟨5 * j.natAbs + 1, fun N hN => hN⟩] with N hN
  have hjle : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  have hjge : -(j.natAbs : ℤ) ≤ j := by
    have := Int.le_natAbs (a := j); omega
  have hk0 : 0 ≤ schurBottomH N j := by unfold schurBottomH; omega
  have hkle : (schurBottomH N j).toNat ≤ N + 1 := by
    unfold schurBottomH; omega
  have hkN1 : ((schurBottomH N j).toNat : ℤ) ≤ (N : ℤ) + 1 := by
    push_cast; omega
  rw [gBz_eq q (N + 1) (schurBottomH N j) hk0 (by push_cast; omega)]
  have hclosed :=
    PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q (N + 1)
      ((schurBottomH N j).toNat) hkle
  have hsb_ne : qPochhammer q ((schurBottomH N j).toNat) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq _
  have hrest_ne : qPochhammer q ((N + 1) - (schurBottomH N j).toNat) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one q hq _
  rw [div_eq_iff (mul_ne_zero hsb_ne hrest_ne)]
  linear_combination -hclosed

private theorem summable_norm_pentExp5H (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun j : ℤ => ‖q‖ ^ pentExp5H j) := by
  have hq0 : (0 : ℝ) ≤ ‖q‖ := norm_nonneg q
  have hgeo : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one hq0 hq
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeo,
          Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeo⟩
  · have key : n ≤ pentExp5H (n : ℤ) := by
      simp only [pentExp5H]
      have hd := two_dvd_j_5j_add_three (n : ℤ)
      have hp : 2 * (n : ℤ) ≤ (n : ℤ) * (5 * (n : ℤ) + 3) := by
        nlinarith [sq_nonneg (n : ℤ), Int.natCast_nonneg n]
      omega
    exact pow_le_pow_of_le_one hq0 (le_of_lt hq) key
  · have key : n ≤ pentExp5H (-(n : ℤ)) := by
      simp only [pentExp5H]
      have hd := two_dvd_j_5j_add_three (-(n : ℤ))
      have hnn1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · have h1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
          nlinarith [h1]
      have hp : 2 * (n : ℤ) ≤ (-(n : ℤ)) * (5 * (-(n : ℤ)) + 3) := by
        nlinarith [hnn1]
      omega
    exact pow_le_pow_of_le_one hq0 (le_of_lt hq) key

/-- **RR Step 5 (H) RHS step B**: `schurRHSH q N` as a ℤ-`tsum`. -/
theorem schurRHSH_eq_tsum (q : ℂ) (N : ℕ) :
    schurRHSH q N
      = ∑' j : ℤ,
          (-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j) := by
  rw [schurRHSH]
  refine (tsum_eq_sum ?_).symm
  intro j hj
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  have hz : gBz q (N + 1) (schurBottomH N j) = 0 := by
    unfold schurBottomH
    rcases hj with hlt | hgt
    · exact gBz_gt q (N + 1) _ (by push_cast; omega)
    · exact gBz_neg q (N + 1) _ (by omega)
  rw [hz, mul_zero]

/-- **RR Step 5 (H) RHS step C — ℤ-Tannery**: `schurRHSH q N →
(∑'_j (-1)^j q^{j(5j+3)/2}) / (q;q)_∞` as `N → ∞`. -/
theorem tendsto_schurRHSH (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => schurRHSH q N) atTop
      (𝓝 ((∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5H j)
            / PartI.Ch04.eulerPentagonalInfiniteProduct q)) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  obtain ⟨C, hC0, hCbnd⟩ := gaussianBinom_norm_le_uniform q hq
  set bnd : ℤ → ℝ := fun j => ‖q‖ ^ pentExp5H j * C with hbnd
  have hsum : Summable bnd := (summable_norm_pentExp5H q hq).mul_right C
  have hpt : ∀ j : ℤ,
      Tendsto (fun N : ℕ =>
          (-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j))
        atTop (𝓝 ((-1 : ℂ) ^ j * q ^ pentExp5H j * (1 / E))) := fun j =>
    tendsto_const_nhds.mul (tendsto_gBz_center_schurBottomH q hq j)
  have hbound : ∀ᶠ N in (atTop : Filter ℕ), ∀ j : ℤ,
      ‖(-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j)‖
        ≤ bnd j := by
    rw [Filter.eventually_atTop]
    refine ⟨0, fun N _ j => ?_⟩
    simp only [hbnd, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one,
               one_zpow, one_mul]
    by_cases hsb : 0 ≤ schurBottomH N j ∧ schurBottomH N j ≤ (N : ℤ) + 1
    · rw [gBz_eq q (N + 1) (schurBottomH N j) hsb.1 (by push_cast; omega)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hCbnd (N + 1) ((schurBottomH N j).toNat) (by omega)
    · have hz : gBz q (N + 1) (schurBottomH N j) = 0 := by
        rcases not_and_or.mp hsb with h | h
        · exact gBz_neg q (N + 1) _ (by omega)
        · exact gBz_gt q (N + 1) _ (by omega)
      rw [hz, norm_zero, mul_zero]; positivity
  have htan := tendsto_tsum_of_dominated_convergence hsum hpt hbound
  have hL : (fun N : ℕ => ∑' j : ℤ,
        (-1 : ℂ) ^ j * q ^ pentExp5H j * gBz q (N + 1) (schurBottomH N j))
      = fun N : ℕ => schurRHSH q N :=
    funext fun N => (schurRHSH_eq_tsum q N).symm
  rw [hL] at htan
  have hR : (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5H j * (1 / E))
      = (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5H j) / E := by
    rw [tsum_mul_right, mul_one_div]
  rw [hR] at htan
  exact htan

/-- **Step 2 of the Rogers-Ramanujan proof (h_step2), UNCONDITIONAL**:
`rrJInf q q · (q;q)_∞ = ∑'_{j:ℤ} (-1)^j q^{j(5j+3)/2}`. -/
theorem rrJInf_q_mul_eulerPentagonal_eq (q : ℂ) (hq : ‖q‖ < 1) :
    rrJInf q q * PartI.Ch04.eulerPentagonalInfiniteProduct q
      = ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2) := by
  set E := PartI.Ch04.eulerPentagonalInfiniteProduct q with hE
  have hE_ne : E ≠ 0 := PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero q hq
  have heq : (fun N : ℕ => schurSumH q N) = fun N : ℕ => schurRHSH q N :=
    funext (schurSumH_eq_schurRHSH q)
  have hL := tendsto_schurSumH_rrJInf q hq
  rw [heq] at hL
  have hR := tendsto_schurRHSH q hq
  have hlim : rrJInf q q
      = (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5H j) / E :=
    tendsto_nhds_unique hL hR
  have hpe : (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ pentExp5H j)
      = ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2) := by
    refine tsum_congr fun j => ?_
    congr 1
    simp only [pentExp5H]
    rw [← zpow_natCast, Int.toNat_of_nonneg (pentH_int_nonneg j)]
  rw [hpe] at hlim
  rw [hlim]
  exact div_mul_cancel₀ _ hE_ne

/-- **Rogers-Ramanujan SECOND identity** (unconditional, `‖q‖<1`, `q≠0`):
`H(q) · (q²;q⁵)_∞ · (q³;q⁵)_∞ = 1`. Mirror of `rogersRamanujan_first`,
discharged by the now-proven `rrJInf_q_mul_eulerPentagonal_eq` (h_step2)
together with `theta_sum_2_eq_mod5_product` and the mod-5 regroup. -/
theorem rogersRamanujan_second (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0) :
    rrJInf q q * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 2 n)
      * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 3 n) = 1 := by
  have h_step2 := rrJInf_q_mul_eulerPentagonal_eq q hq
  have h_theta := PartI.Ch04.theta_sum_2_eq_mod5_product q hq hq_ne
  have h_regroup := PartI.Ch04.eulerPentagonalInfiniteProduct_eq_mod5_regroup q hq
  have h_ne5 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 5 (by norm_num)
  have h_ne4 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 4 (by norm_num)
  have h_ne1 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 1 (by norm_num)
  have h_combined :
      rrJInf q q *
        ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 1 n) := by
    rw [show
        rrJInf q q *
          ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
        (rrJInf q q * PartI.Ch04.eulerPentagonalInfiniteProduct q) by
      rw [h_regroup]]
    rw [h_step2, h_theta]
  have h_factor :
      (∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h_ne1 h_ne4) h_ne5
  have h_simplified :
      rrJInf q q * (∏' n, PartI.Ch04.rrMod5Factor q 2 n)
        * (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) := by
    have := h_combined
    linear_combination this
  have := mul_right_cancel₀ h_factor (h_simplified.trans (one_mul _).symm)
  exact this

end Complex

end Ch07
end PartII
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Rogers--Ramanujan facade

The pinned q-series dependency proves the first Rogers--Ramanujan identity
by Schur's finite recurrence and two Tannery limits.  This facade exposes its
analytic series and mod-five product factors in the notation used by RNotes.
-/

namespace RNotes.Upstream

noncomputable abbrev rogersRamanujanFirstSeries (q : ℂ) : ℂ :=
  RNotesQseries.PartII.Ch07.rrJInf 1 q

noncomputable abbrev modFiveProduct (q : ℂ) (k : ℕ) : ℂ :=
  ∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor q k n

/-- The upstream `J(1,q)` series is the first Rogers--Ramanujan sum. -/
theorem rogersRamanujanFirstSeries_eq_tsum (q : ℂ) :
    rogersRamanujanFirstSeries q =
      ∑' n : ℕ, q ^ (n * n) / finiteQPochhammer q n := by
  unfold rogersRamanujanFirstSeries
    RNotesQseries.PartII.Ch07.rrJInf
  apply tsum_congr
  intro n
  rw [RNotesQseries.PartII.Ch07.rrJTerm_eq]
  simp

/-- A mod-five factor product is the corresponding analytic q-Pochhammer. -/
theorem modFiveProduct_eq_qPochhammer (q : ℂ) (k : ℕ) :
    modFiveProduct q k = qPochhammerInfinity (q ^ k) (q ^ 5) := by
  unfold modFiveProduct qPochhammerInfinity
  apply tprod_congr
  intro n
  simp only [RNotesQseries.PartI.Ch04.rrMod5Factor,
    qPochhammerFactor, pow_add, pow_mul]





/-- The first Rogers--Ramanujan identity in multiplicative form. -/
theorem rogersRamanujan_first
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rogersRamanujanFirstSeries q * modFiveProduct q 1 *
        modFiveProduct q 4 = 1 :=
  RNotesQseries.PartII.Ch07.rogersRamanujan_first q hq hq0

end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited second Rogers--Ramanujan facade

This module keeps the heavier `J(q,q)` Schur/Tannery development separate
from the first Rogers--Ramanujan facade so earlier import fingerprints remain
stable.
-/

namespace RNotes.Upstream

noncomputable abbrev rogersRamanujanSecondSeries (q : ℂ) : ℂ :=
  RNotesQseries.PartII.Ch07.rrJInf q q

/-- The upstream `J(q,q)` series is the second Rogers--Ramanujan sum. -/
theorem rogersRamanujanSecondSeries_eq_tsum (q : ℂ) :
    rogersRamanujanSecondSeries q =
      ∑' n : ℕ, q ^ (n ^ 2 + n) / finiteQPochhammer q n := by
  unfold rogersRamanujanSecondSeries
    RNotesQseries.PartII.Ch07.rrJInf
  apply tsum_congr
  intro n
  rw [RNotesQseries.PartII.Ch07.rrJTerm_eq]
  simp only [pow_two]
  rw [← pow_add]
  congr 2
  ring

/-- The second Rogers--Ramanujan identity in multiplicative form. -/
theorem rogersRamanujan_second
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rogersRamanujanSecondSeries q * modFiveProduct q 2 *
        modFiveProduct q 3 = 1 :=
  RNotesQseries.PartII.Ch07.rogersRamanujan_second q hq hq0

end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.2 (Rogers--Ramanujan identities)

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 87
(one-based PDF page 97); lost notebook p. 347.
Candidates: `AB-LN-P1-C03-ENTRY-03.02.02-P01` (first identity),
`AB-LN-P1-C03-ENTRY-03.02.02-P02` (second identity).

Verbatim (rendered page read by eye):

    Entry 3.2.2 (Rogers–Ramanujan Identities; p. 347). If G(q) and H(q) are
    defined by (3.1.3), then
        G(q) = 1/((q;q⁵)_∞ (q⁴;q⁵)_∞)   and   H(q) = 1/((q²;q⁵)_∞ (q³;q⁵)_∞).

with `G(q) = ∑ q^{n²}/(q;q)_n`, `H(q) = ∑ q^{n(n+1)}/(q;q)_n`, `|q| < 1`.

Numerical check (mpmath, 40 digits, 600-factor products): residuals ≤ 7e-41 at
`q = 0.3, 0.2+0.35i, −0.5+0.1i`.  Verdict: TRUE.

Proof: the audited upstream Rogers--Ramanujan identities
(`RNotes.Upstream.rogersRamanujan_first/second`), plus the trivial case `q = 0`.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_2

open RNotes.PartI.Chapter03

lemma G_zero : G 0 = 1 := by
  unfold G
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

lemma H_zero : H 0 = 1 := by
  unfold H
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

lemma G_eq_upstream (q : ℂ) : G q = RNotes.Upstream.rogersRamanujanFirstSeries q := by
  rw [RNotes.Upstream.rogersRamanujanFirstSeries_eq_tsum]
  rfl

lemma H_eq_upstream (q : ℂ) : H q = RNotes.Upstream.rogersRamanujanSecondSeries q := by
  rw [RNotes.Upstream.rogersRamanujanSecondSeries_eq_tsum]
  unfold H
  apply tsum_congr
  intro n
  congr 2
  ring

/-- Entry 3.2.2, first Rogers--Ramanujan identity. -/
theorem entry_3_2_2_G (q : ℂ) (hq : ‖q‖ < 1) :
    G q = 1 / (poch q (q ^ 5) * poch (q ^ 4) (q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [G_zero]
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have h := RNotes.Upstream.rogersRamanujan_first q hq hq0
    rw [RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer, pow_one] at h
    rw [G_eq_upstream]
    apply eq_one_div_of_mul_eq_one_left
    rw [← mul_assoc]
    exact h

/-- Entry 3.2.2, second Rogers--Ramanujan identity. -/
theorem entry_3_2_2_H (q : ℂ) (hq : ‖q‖ < 1) :
    H q = 1 / (poch (q ^ 2) (q ^ 5) * poch (q ^ 3) (q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [H_zero]
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have h := RNotes.Upstream.rogersRamanujan_second q hq hq0
    rw [RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer] at h
    rw [H_eq_upstream]
    apply eq_one_div_of_mul_eq_one_left
    rw [← mul_assoc]
    exact h



end RNotes.PartI.Chapter03.Entry_3_2_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite q-Pochhammer algebra

These identities use only the recursive finite q-Pochhammer symbol. Keeping
them below the analytic product layer lets finite certificates depend on
algebra alone.
-/

namespace RNotes













end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite-to-analytic q-Pochhammer bridge

The public dependency defines `(a;q)_n` recursively, while the analytic
interface defines `(a;q)_∞` as a topological infinite product. This file
identifies the recursive finite symbol with Mathlib's range product and then
uses `HasProd` to prove convergence to the analytic value.
-/

namespace RNotes

open Filter
open scoped Topology





/-! ## Analytic limit -/





/-! ## Finite-prefix and infinite-tail factorization -/

























end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-binomial theorem

This file develops the analytic series

`sum n >= 0, (a;q)_n / (q;q)_n * z^n`

from the finite q-Pochhammer interface. Convergence and denominator
nonvanishing are explicit; no totalized quotient is used as evidence that the
source expression is defined.
-/

namespace RNotes

open Filter
open scoped Topology

/-- The coefficient `(a;q)_n / (q;q)_n` in the analytic q-binomial series. -/
noncomputable def qBinomialCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch a q n / Upstream.finiteQPoch q q n

/-- A term of the analytic q-binomial series. -/
noncomputable def qBinomialTerm (a q z : ℂ) (n : ℕ) : ℂ :=
  qBinomialCoefficient a q n * z ^ n



@[simp] theorem qBinomialCoefficient_zero (a q : ℂ) :
    qBinomialCoefficient a q 0 = 1 := by
  simp [qBinomialCoefficient]

@[simp] theorem qBinomialTerm_zero (a q z : ℂ) :
    qBinomialTerm a q z 0 = 1 := by
  simp [qBinomialTerm]













/-! ## Functional equation and iteration -/







/-! ## Analytic q-binomial theorem -/



/--
If both the product parameter and the base have norm less than one, the
analytic q-Pochhammer product is nonzero.
-/
theorem qPochhammerInfinity_ne_zero_of_norm_lt_one
    (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q ≠ 0 := by
  apply qPochhammerInfinity_ne_zero a q hq
  intro n
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖a‖ * ‖q‖ ^ n = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hqpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hlt : ‖a‖ * ‖q‖ ^ n < 1 := by
    nlinarith [norm_nonneg a, norm_nonneg q,
      pow_nonneg (norm_nonneg q) n]
  exact (ne_of_lt hlt) hnorm



end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Literal RR continued fraction and Schur convergents (Q16912)

The finite literal nested fraction agrees with the Schur quotient on its
regular locus. For each fixed complex q with norm less than one, every
sufficiently deep literal approximant is regular.

The proof uses the small-coefficient forward recurrence inequality,
including the case where a shifted continuant has a zero at a late index.
This avoids incorrectly assuming that all finite nested fractions are
regular throughout the complex unit disk.

Key results:
1. K: forward continuant with first coefficient q^(k+1)
2. K_back: splitting identity on first partial numerator
3. K_eq_rrPoly, K_eq_rrPolyH: alignment with pinned G/H polynomials
4. TailRegular: every continuant on backward-evaluation diagonal is nonzero
5. cfTail_eq_continuant_of_regular: exact finite quotient on regular locus
6. Fapprox_eq_schur_of_regular: Fapprox is Schur quotient when regular
7. exists_regular_depth: every sufficiently deep literal nested fraction is regular
8. eventually_Fapprox_eq_schur: Fapprox eventually equals Schur quotient
9. Fapprox_tendsto_H_div_G: convergence on entire complex unit disk
10. F_eq_H_div_G, C_eq_G_div_H: limit identifications
11. cfTail_ofReal, rrApprox_ofReal, srApprox_ofReal: real-to-complex bridges
12. rrApprox_tendsto_real_H_div_G, srApprox_tendsto_real_H_div_G: real limits
-/

namespace RNotes.PartI.Chapter03.RRConvergentBridge

open Filter Topology
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.Entry_3_2_2
open RNotesQseries.PartII.Ch07

/-- Forward continuant with first coefficient q^(k+1).
The index n+1 corresponds to n partial numerators. -/
noncomputable def K (q : ℂ) (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n+2 => K q k (n+1) + q^(k+n+1)*K q k n

@[simp] lemma K_zero (q : ℂ) (k : ℕ) : K q k 0 = 1 := rfl
@[simp] lemma K_one (q : ℂ) (k : ℕ) : K q k 1 = 1 := rfl

lemma K_step (q : ℂ) (k n : ℕ) :
    K q k (n+2) = K q k (n+1)+q^(k+n+1)*K q k n := rfl

/-- Splitting the same continuant on its first rather than last
partial numerator. No field division appears in this identity. -/
theorem K_back (q : ℂ) :
    ∀ n k : ℕ,
      K q k (n+2) =
        K q (k+1) (n+1)+q^(k+1)*K q (k+2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro k
      match n with
      | 0 =>
          simp [K_step]
      | 1 =>
          rw [show (1:ℕ)+2=1+2 by rfl, K_step q k 1,
            K_step q k 0, K_step q (k+1) 0]
          simp only [K_zero,K_one,mul_one,Nat.add_zero]
          rw [show k+1+1=k+2 by omega]
          ring_nf <;> simp only [K_one] <;> ring
      | m+2 =>
          rw [K_step q k (m+2)]
          rw [show m+2+1=(m+1)+2 by omega,
            ih (m+1) (by omega) k, ih m (by omega) k]
          rw [K_step q (k+1) (m+1), K_step q (k+2) m]
          rw [show (k+1)+(m+1)+1=k+(m+2)+1 by omega,
            show (k+2)+m+1=k+(m+2)+1 by omega]
          ring

/-- Align the actual forward recursion with the pinned G-polynomial. -/
theorem K_eq_rrPoly (q : ℂ) (n : ℕ) :
    K q 0 n = rrPoly q n := by
  symm
  refine rrPoly_eq_of_recurrence q (K q 0) rfl rfl ?_ n
  intro j
  simpa only [Nat.zero_add] using K_step q 0 j

/-- Align the shifted recursion with the pinned H-polynomial. -/
theorem K_eq_rrPolyH (q : ℂ) (n : ℕ) :
    K q 1 n = rrPolyH q n := by
  symm
  refine rrPolyH_eq_of_recurrence q (K q 1) rfl rfl ?_ n
  intro j
  simpa only [show 1+j+1=j+2 by omega] using K_step q 1 j

/-- All continuants at q=0 are one (all recurrence weights have
strictly positive exponent). -/
lemma K_at_zero (k : ℕ) : ∀ n : ℕ, K 0 k n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | m+2 =>
          rw [K_step,zero_pow (by omega : k+m+1 ≠ 0),
            zero_mul,add_zero]
          exact ih (m+1) (by omega)

/-! ## Finite division bridge -/

/-- Every continuant on the backward-evaluation diagonal is nonzero.
This is stronger than merely having a nonzero final denominator. -/
def TailRegular (q : ℂ) (n k : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n+1 → K q (k+i) (n+1-i) ≠ 0

lemma TailRegular.head {q : ℂ} {n k : ℕ}
    (h : TailRegular q n k) : K q k (n+1) ≠ 0 := by
  simpa only [Nat.add_zero,Nat.sub_zero] using h 0 (by omega)

lemma TailRegular.den {q : ℂ} {n k : ℕ}
    (h : TailRegular q n k) : K q (k+1) n ≠ 0 := by
  simpa only [show n+1-1=n by omega] using h 1 (by omega)

lemma TailRegular.next {q : ℂ} {n k : ℕ}
    (h : TailRegular q (n+1) k) : TailRegular q n (k+1) := by
  intro i hi
  have hh := h (i+1) (by omega)
  simpa only [show k+(i+1)=k+1+i by omega,
    show n+1+1-(i+1)=n+1-i by omega] using hh

/-- The exact finite backward-tail quotient on its regular locus. -/
theorem cfTail_eq_continuant_of_regular (q : ℂ) :
    ∀ n k : ℕ, TailRegular q n k →
      cfTail q n k = K q k (n+1)/K q (k+1) n := by
  intro n
  induction n with
  | zero =>
      intro k _
      simp [cfTail]
  | succ n ih =>
      intro k h
      have hsub := TailRegular.next h
      change 1+q^(k+1)/cfTail q n (k+1) =
        K q k (n+2)/K q (k+1) (n+1)
      rw [ih (k+1) hsub,K_back q n k]
      field_simp [TailRegular.head hsub,TailRegular.den hsub] <;> ring

/-- The original Chapter03 Fapprox is the finite Schur quotient
whenever its literal nested evaluation is regular. -/
theorem Fapprox_eq_schur_of_regular (q : ℂ) (n : ℕ)
    (h : TailRegular q n 0) :
    Fapprox q n = rrPolyH q n / rrPoly q (n+1) := by
  rw [Fapprox,cfTail_eq_continuant_of_regular q n 0 h,
    ← K_eq_rrPolyH q n,← K_eq_rrPoly q (n+1)]
  field_simp [TailRegular.head h,TailRegular.den h] <;> ring

/-! ## Eventual regularity on the full complex disk -/

/-- A zero cannot be followed by another zero when q is nonzero. -/
lemma K_next_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    ∀ n : ℕ, K q k n = 0 → K q k (n+1) ≠ 0 := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro h1 h2
      have hm : q^(k+n+1)*K q k n = 0 := by
        have hh : K q k (n+2) = 0 := h2
        rw [K_step,h1,zero_add] at hh
        exact hh
      exact ih ((mul_eq_zero.mp hm).resolve_left
        (pow_ne_zero _ hq0)) h1

/-- A small coefficient preserves a nonzero current continuant
and the relation norm(previous) <= 2 * norm(current). -/
private lemma K_good_step (q : ℂ) (k n : ℕ)
    (hc : ‖q^(k+n+1)‖ ≤ (1/4:ℝ))
    (hn : K q k (n+1) ≠ 0)
    (hr : ‖K q k n‖ ≤ 2*‖K q k (n+1)‖) :
    K q k (n+2) ≠ 0 ∧
      ‖K q k (n+1)‖ ≤ 2*‖K q k (n+2)‖ := by
  have hm : ‖q^(k+n+1)*K q k n‖ ≤ (1/2:ℝ)*‖K q k (n+1)‖ := by
    rw [norm_mul]
    calc
      ‖q^(k+n+1)‖*‖K q k n‖ ≤ (1/4:ℝ)*‖K q k n‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ (1/4:ℝ)*(2*‖K q k (n+1)‖) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have he : K q k (n+2)-q^(k+n+1)*K q k n = K q k (n+1) := by
    rw [K_step]
    ring
  have htri : ‖K q k (n+1)‖ ≤
      ‖K q k (n+2)‖+‖q^(k+n+1)*K q k n‖ := by
    simpa only [he] using
      norm_sub_le (K q k (n+2)) (q^(k+n+1)*K q k n)
  have hr' : ‖K q k (n+1)‖ ≤ 2*‖K q k (n+2)‖ := by
    linarith only [hm,htri]
  refine ⟨?_,hr'⟩
  intro hz
  rw [hz,norm_zero,mul_zero] at hr'
  have hp : 0 < ‖K q k (n+1)‖ := norm_pos_iff.mpr hn
  linarith only [hp,hr']

/-- Iterate the same inequality starting at an arbitrary index. -/
private lemma K_good_run (q : ℂ) (k N : ℕ)
    (hc : ∀ n : ℕ, N ≤ n → ‖q^(k+n+1)‖ ≤ (1/4:ℝ))
    (h0 : K q k (N+1) ≠ 0)
    (hr : ‖K q k N‖ ≤ 2*‖K q k (N+1)‖) :
    ∀ j : ℕ,
      K q k (N+j+1) ≠ 0 ∧
        ‖K q k (N+j)‖ ≤ 2*‖K q k (N+j+1)‖ := by
  intro j
  induction j with
  | zero =>
      simpa only [Nat.add_zero] using And.intro h0 hr
  | succ j ih =>
      have hh := K_good_step q k (N+j)
        (hc (N+j) (by omega)) ih.1 ih.2
      simpa only [Nat.add_succ] using hh

/-- A uniform cutoff in the exponent beyond which the recurrence
coefficient has norm at most one quarter. -/
lemma exists_small_power_cutoff (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ L : ℕ, ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ) := by
  have ht : Tendsto (fun m : ℕ => ‖q‖^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have he : ∀ᶠ m : ℕ in atTop, ‖q‖^m ≤ (1/4:ℝ) :=
    ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp he
  refine ⟨L,?_⟩
  intro m hm
  rw [norm_pow]
  exact hL m hm

/-- At large starting index, every length is regular. -/
theorem K_nonzero_of_large_start (q : ℂ) (L : ℕ)
    (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ))
    (k : ℕ) (hk : L ≤ k) (n : ℕ) :
    K q k n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n =>
      have hh := K_good_run q k 0
        (fun j _ => hL (k+j+1) (by omega))
        (by simp) (by norm_num) n
      simpa only [Nat.zero_add,Nat.succ_eq_add_one] using hh.1

/-- A fixed shifted continuant has only finitely many zero lengths.
If a zero occurs after the small-coefficient cutoff, its successor
is nonzero, and the forward propagation makes it the last zero. -/
theorem K_eventually_nonzero_of_cutoff (q : ℂ) (hq0 : q ≠ 0)
    (L : ℕ) (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ))
    (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K q k n ≠ 0 := by
  by_cases hex : ∃ m : ℕ, L ≤ m ∧ K q k m = 0
  · obtain ⟨m,hm,hzero⟩ := hex
    have hnext := K_next_ne_zero q hq0 k m hzero
    have hrel : ‖K q k m‖ ≤ 2*‖K q k (m+1)‖ := by
      rw [hzero,norm_zero]
      positivity
    have hrun := K_good_run q k m
      (fun j hj => hL (k+j+1) (by omega)) hnext hrel
    refine ⟨m+1,?_⟩
    intro n hn
    have hh := (hrun (n-(m+1))).1
    simpa only [show m+(n-(m+1))+1=n by omega] using hh
  · refine ⟨L,?_⟩
    intro n hn hz
    exact hex ⟨n,hn,hz⟩

/-- Finite intersection of the eventual bounds over the starting indices
below B. This avoids any claim of uniformity over all complex q. -/
private lemma K_uniform_short_starts (q : ℂ) (hq0 : q ≠ 0)
    (L : ℕ) (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ)) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ k : ℕ, k < B →
      ∀ n : ℕ, N ≤ n → K q k n ≠ 0 := by
  intro B
  induction B with
  | zero =>
      refine ⟨0,?_⟩
      intro k hk
      omega
  | succ B ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := K_eventually_nonzero_of_cutoff q hq0 L hL B
      refine ⟨max N M,?_⟩
      intro k hk n hn
      by_cases h : k < B
      · exact hN k h n (le_trans (le_max_left N M) hn)
      · have he : k=B := by omega
        subst k
        exact hM n (le_trans (le_max_right N M) hn)

/-- Every sufficiently deep literal nested fraction is regular.
There is no additional regularity assumption in the convergence theorem. -/
theorem exists_regular_depth (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → TailRegular q n 0 := by
  by_cases hq0 : q = 0
  · subst q
    refine ⟨0,?_⟩
    intro n _ i _
    rw [K_at_zero]
    norm_num
  · obtain ⟨L,hL⟩ := exists_small_power_cutoff q hq
    obtain ⟨N,hN⟩ := K_uniform_short_starts q hq0 L hL L
    refine ⟨N+L,?_⟩
    intro n hn i hi
    change K q (0+i) (n+1-i) ≠ 0
    rw [Nat.zero_add]
    by_cases h : L ≤ i
    · exact K_nonzero_of_large_start q L hL i h (n+1-i)
    · exact hN i (by omega) (n+1-i) (by omega)

theorem eventually_TailRegular (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in atTop, TailRegular q n 0 := by
  obtain ⟨N,hN⟩ := exists_regular_depth q hq
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩

theorem eventually_Fapprox_eq_schur (q : ℂ) (hq : ‖q‖ < 1) :
    Fapprox q =ᶠ[atTop]
      (fun n : ℕ => rrPolyH q n / rrPoly q (n+1)) := by
  filter_upwards [eventually_TailRegular q hq] with n hn
  exact Fapprox_eq_schur_of_regular q n hn

/-! ## Schur/Tannery limits and Entry 3.2.2 nonvanishing -/

private lemma norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ)
    (hn : n ≠ 0) : ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma residue_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : poch (q^k) (q^5) ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (norm_pow_lt q hq k hk) (norm_pow_lt q hq 5 (by decide))

/-- Nonvanishing on the complete disk, from the proved product identity. -/
theorem G_ne_zero_disk (q : ℂ) (hq : ‖q‖ < 1) : G q ≠ 0 := by
  rw [entry_3_2_2_G q hq]
  have h1 : poch q (q^5) ≠ 0 := by
    simpa only [pow_one] using residue_ne_zero q hq 1 (by decide)
  exact div_ne_zero one_ne_zero (mul_ne_zero h1
    (residue_ne_zero q hq 4 (by decide)))



theorem rrPoly_tendsto_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPoly q) atTop (𝓝 (G q)) := by
  have hfun : rrPoly q = (fun N : ℕ => schurSum q N) := by
    funext N
    exact rrPoly_eq_schurSum q N
  rw [hfun,G_eq_upstream]
  simpa only [RNotes.Upstream.rogersRamanujanFirstSeries] using
    tendsto_schurSum_rrJInf q hq

theorem rrPolyH_tendsto_H (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPolyH q) atTop (𝓝 (H q)) := by
  have hfun : rrPolyH q = (fun N : ℕ => schurSumH q N) := by
    funext N
    exact rrPolyH_eq_schurSumH q N
  rw [hfun,H_eq_upstream]
  simpa only [RNotes.Upstream.rogersRamanujanSecondSeries] using
    tendsto_schurSumH_rrJInf q hq

theorem rrPoly_succ_tendsto_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => rrPoly q (n+1)) atTop (𝓝 (G q)) := by
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b,fun n hn => by omega⟩
  exact (rrPoly_tendsto_G q hq).comp hshift

theorem schur_quotient_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => rrPolyH q n / rrPoly q (n+1))
      atTop (𝓝 (H q / G q)) :=
  (rrPolyH_tendsto_H q hq).div (rrPoly_succ_tendsto_G q hq)
    (G_ne_zero_disk q hq)

/-- Headline theorem: convergence of the ORIGINAL literal Fapprox
on the entire complex unit disk, including q=0. -/
theorem Fapprox_tendsto_H_div_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (Fapprox q) atTop (𝓝 (H q / G q)) :=
  (tendsto_congr' (eventually_Fapprox_eq_schur q hq)).2
    (schur_quotient_tendsto q hq)







/-! ## Real-to-complex bridge for the literal Chapter 2 recursion -/

/-- This transport is unconditional, since the embedding of real fields
preserves even totalized division. No nonzero premise is needed for casts. -/
theorem cfTail_ofReal (x : ℝ) (n k : ℕ) :
    (RNotes.PartI.Chapter02.cfTail x n k : ℂ) =
      cfTail (x:ℂ) n k := by
  induction n generalizing k with
  | zero =>
      simp [RNotes.PartI.Chapter02.cfTail,cfTail]
  | succ n ih =>
      simp only [RNotes.PartI.Chapter02.cfTail,cfTail,
        Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,
        Complex.ofReal_pow,ih]



/-- The signed real approximant uses the negative nome, but the SAME
positive real fifth-root factor; no principal complex fifth root occurs. -/
theorem srApprox_ofReal (q : ℝ) (n : ℕ) :
    (RNotes.PartI.Chapter02.srApprox q n : ℂ) =
      ((q^((1:ℝ)/5):ℝ):ℂ)*Fapprox (-(q:ℂ)) n := by
  rw [RNotes.PartI.Chapter02.srApprox,Complex.ofReal_div,
    cfTail_ofReal,Complex.ofReal_neg,Fapprox]
  simp only [div_eq_mul_inv,one_mul]



theorem srApprox_tendsto_real_H_div_G (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (RNotes.PartI.Chapter02.srApprox q) atTop
      (𝓝 (q^((1:ℝ)/5)*(H (-(q:ℂ))/G (-(q:ℂ))).re)) := by
  have hqc : ‖(-(q:ℂ))‖ < 1 := by
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hq] using hq1
  let a : ℝ := q^((1:ℝ)/5)
  have hc : Tendsto (fun n : ℕ =>
      (RNotes.PartI.Chapter02.srApprox q n : ℂ)) atTop
      (𝓝 ((a:ℂ)*(H (-(q:ℂ))/G (-(q:ℂ))))) := by
    have hh : Tendsto (fun n : ℕ => (a:ℂ)*Fapprox (-(q:ℂ)) n)
        atTop (𝓝 ((a:ℂ)*(H (-(q:ℂ))/G (-(q:ℂ))))) :=
      (tendsto_const_nhds (x := (a:ℂ))).mul
        (Fapprox_tendsto_H_div_G (-(q:ℂ)) hqc)
    simpa only [a,srApprox_ofReal] using hh
  have hr := (Complex.continuous_re.tendsto _).comp hc
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,a] using hr

end RNotes.PartI.Chapter03.RRConvergentBridge

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 2: elementary facts about the real `(a;q)_∞`

Convergence, positivity, the even/odd splitting and Euler's identity
`(-q;q)_∞ (q;q^2)_∞ = 1` (2.5.4) for the real product `qPochR`.
-/

namespace RNotes.PartI.Chapter02

open Filter

theorem summable_abs_mul_pow (a q : ℝ) (hq : |q| < 1) :
    Summable (fun n : ℕ => |a * q ^ n|) := by
  have hg : Summable (fun n : ℕ => |q| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg q) hq
  refine (hg.mul_left |a|).congr ?_
  intro n
  simp [abs_mul, abs_pow]

theorem qPochR_multipliable (a q : ℝ) (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 - a * q ^ n) := by
  have h : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    simpa [Real.norm_eq_abs, abs_neg] using summable_abs_mul_pow a q hq
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable h

theorem qPochR_pos (a q : ℝ) (ha : |a| < 1) (hq : |q| < 1) : 0 < qPochR a q := by
  have hfac : ∀ n : ℕ, 0 < 1 - a * q ^ n := by
    intro n
    have h1 : |a * q ^ n| < 1 := by
      rw [abs_mul, abs_pow]
      calc |a| * |q| ^ n ≤ |a| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg q) hq.le) (abs_nonneg a)
        _ < 1 := by simpa using ha
    have := (abs_lt.mp h1).2
    linarith
  have hs : Summable (fun n : ℕ => Real.log (1 + -(a * q ^ n))) := by
    apply Real.summable_log_one_add_of_summable
    have := summable_abs_mul_pow a q hq
    exact (this.of_abs).neg
  rw [qPochR, ← Real.rexp_tsum_eq_tprod hfac (by simpa [sub_eq_add_neg] using hs)]
  exact Real.exp_pos _









end RNotes.PartI.Chapter02

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan's direct two-parameter theta function

The direct exponent convention avoids square-root choices when translating
`f(a,b)` into a `q,z` theta parametrization.
-/

namespace RNotes

open Filter Topology

/-- Exponent of `a` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaForwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n + 1) / 2)

/-- Exponent of `b` in the `n`th bilateral term of Ramanujan's `f(a,b)`. -/
def thetaBackwardExponent (n : ℤ) : ℕ :=
  Int.toNat (n * (n - 1) / 2)

def ramanujanThetaTerm (a b : ℂ) (n : ℤ) : ℂ :=
  a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n

/-- Raw bilateral sum. Public analytic theorems also require `ThetaSummable`. -/
noncomputable def ramanujanTheta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, ramanujanThetaTerm a b n



/-! ## Unilateral decomposition and convergence -/

/-- Integer-valued form of the forward triangular exponent. -/
def thetaForwardInteger (n : ℤ) : ℤ :=
  n * (n + 1) / 2

/-- Integer-valued form of the backward triangular exponent. -/
def thetaBackwardInteger (n : ℤ) : ℤ :=
  n * (n - 1) / 2

theorem thetaForwardInteger_nonneg (n : ℤ) : 0 ≤ thetaForwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaBackwardInteger_nonneg (n : ℤ) : 0 ≤ thetaBackwardInteger n := by
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · by_cases hz : n = 0
    · simp [hz]
    · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem thetaForwardExponent_cast (n : ℤ) :
    ((thetaForwardExponent n : ℕ) : ℤ) = thetaForwardInteger n :=
  Int.toNat_of_nonneg (thetaForwardInteger_nonneg n)

theorem thetaBackwardExponent_cast (n : ℤ) :
    ((thetaBackwardExponent n : ℕ) : ℤ) = thetaBackwardInteger n :=
  Int.toNat_of_nonneg (thetaBackwardInteger_nonneg n)

@[simp] theorem thetaForwardExponent_natCast (n : ℕ) :
    thetaForwardExponent (n : ℤ) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) + 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  simp

@[simp] theorem thetaBackwardExponent_natCast (n : ℕ) :
    thetaBackwardExponent (n : ℤ) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (n : ℤ) : ℕ) : ℤ) =
      (n * ((n : ℤ) - 1) / 2).toNat by rfl]
  rw [Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaForwardExponent_neg_natCast (n : ℕ) :
    thetaForwardExponent (-(n : ℤ)) = n * (n - 1) / 2 := by
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 :=
    Int.ediv_nonneg hprod (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaForwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) + 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) + 1) / 2 =
        (n : ℤ) * ((n : ℤ) - 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  cases n <;> simp

@[simp] theorem thetaBackwardExponent_neg_natCast (n : ℕ) :
    thetaBackwardExponent (-(n : ℤ)) = n * (n + 1) / 2 := by
  have hnonneg :
      (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 :=
    Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
  apply Int.ofNat_inj.mp
  rw [show ((thetaBackwardExponent (-(n : ℤ)) : ℕ) : ℤ) =
      ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2).toNat by rfl]
  have heq :
      (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 =
        (n : ℤ) * ((n : ℤ) + 1) / 2 := by
    congr 1
    ring
  rw [heq, Int.toNat_of_nonneg hnonneg]
  simp

/-- One unilateral tail of a direct Ramanujan theta series. -/
def thetaNatTerm (c q : ℂ) (n : ℕ) : ℂ :=
  c ^ n * q ^ Nat.choose n 2

theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

theorem forward_triangular_eq_choose_add (n : ℕ) :
    n * (n + 1) / 2 = Nat.choose n 2 + n := by
  calc
    n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    _ = Nat.choose n 2 + n := choose_two_succ n





theorem ramanujanThetaTerm_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (n : ℤ) = thetaNatTerm a (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_natCast,
    thetaBackwardExponent_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring

theorem ramanujanThetaTerm_neg_natCast (a b : ℂ) (n : ℕ) :
    ramanujanThetaTerm a b (-(n : ℤ)) = thetaNatTerm b (a * b) n := by
  rw [ramanujanThetaTerm, thetaForwardExponent_neg_natCast,
    thetaBackwardExponent_neg_natCast, forward_triangular_eq_choose_add,
    ← Nat.choose_two_right]
  simp only [thetaNatTerm, pow_add, mul_pow]
  ring



/-! ## Degenerate parameters -/





/-! ## The exceptional specialization `f(-1,b)` -/



























end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Jacobi triple-product facade

This module isolates the large Chapter 3 dependency.  The public theorem below
is the only upstream analytic result used by the direct Ramanujan-theta bridge.
-/

namespace RNotes.Upstream

noncomputable abbrev jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct q z

noncomputable abbrev jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteSeries q z

theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  RNotesQseries.PartI.Ch02.jacobiTripleProduct q z hq hz

theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z =
      ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductNatFactor q z n :=
  RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_natFactor q z

end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Direct Jacobi triple product for Ramanujan's `f(a,b)`

The public representation stays in the direct two-parameter notation.  A
square root of `a*b` is chosen only inside the proof that transports the
audited `q,z` Jacobi triple product; the term and product calculations
eliminate that choice.
-/

namespace RNotes

/-- The direct q-Pochhammer product attached to Ramanujan's `f(a,b)`. -/
noncomputable def ramanujanThetaProduct (a b : ℂ) : ℂ :=
  qPochhammerInfinity (-a) (a * b) *
    qPochhammerInfinity (-b) (a * b) *
      qPochhammerInfinity (a * b) (a * b)

theorem thetaTerm_eq_jacobiTerm_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℤ) :
    ramanujanThetaTerm a b n = (a / r) ^ n * r ^ (n ^ 2) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hchoose : ∀ m : ℕ, 2 * Nat.choose m 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hs : Nat.choose (Nat.succ m) 2 = Nat.choose m 2 + m := by
          simpa [Nat.succ_eq_add_one] using choose_two_succ m
        rw [hs]
        calc
          2 * (Nat.choose m 2 + m) + (m + 1) =
              (2 * Nat.choose m 2 + m) + (2 * m + 1) := by omega
          _ = m ^ 2 + (2 * m + 1) := by rw [ih]
          _ = (m + 1) ^ 2 := by ring
  cases n with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, ramanujanThetaTerm_natCast,
        thetaNatTerm, zpow_natCast]
      have hz :
          ((n : ℤ) ^ 2) = ((2 * Nat.choose n 2 + n : ℕ) : ℤ) := by
        exact_mod_cast (hchoose n).symm
      rw [hz, zpow_natCast]
      rw [div_pow, pow_add, pow_mul, hr, mul_pow]
      field_simp [hr0]
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
      rw [ramanujanThetaTerm_neg_natCast]
      simp only [thetaNatTerm, zpow_neg, zpow_natCast, inv_mul_eq_div]
      have hz :
          (-((n + 1 : ℕ) : ℤ)) ^ 2 =
            ((2 * Nat.choose (n + 1) 2 + (n + 1) : ℕ) : ℤ) := by
        rw [neg_sq]
        exact_mod_cast (hchoose (n + 1)).symm
      rw [hz, zpow_natCast]
      rw [pow_add r (2 * Nat.choose (n + 1) 2) (n + 1),
        pow_mul r 2 (Nat.choose (n + 1) 2), hr, div_pow, mul_pow]
      field_simp [ha, hr0]
      rw [← pow_mul r (n + 1) 2, Nat.mul_comm (n + 1) 2,
        pow_mul r 2 (n + 1), hr, mul_pow]
      ring

theorem jacobiProductNatFactor_eq_thetaProductFactor_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℕ) :
    RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n =
      qPochhammerFactor (-a) (a * b) n *
        qPochhammerFactor (-b) (a * b) n *
          qPochhammerFactor (a * b) (a * b) n := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  simp only [RNotesQseries.PartI.Ch02.jacobiProductNatFactor,
    RNotesQseries.PartI.Ch02.jacobiProductEvenFactor,
    RNotesQseries.PartI.Ch02.jacobiProductOddFactor,
    qPochhammerFactor]
  have heven : r ^ (2 * (n + 1)) = (a * b) ^ (n + 1) := by
    rw [pow_mul, hr]
  have hodd : r ^ (2 * (n + 1) - 1) = r * (a * b) ^ n := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      pow_add, pow_mul, hr]
    ring
  rw [heven, hodd]
  field_simp [ha, hr0]
  rw [hr]
  ring

theorem jacobiInfiniteProduct_eq_thetaProduct_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a * b‖ < 1) (hr : r ^ 2 = a * b) :
    RNotes.Upstream.jacobiInfiniteProduct r (a / r) =
      ramanujanThetaProduct a b := by
  have h1 : Multipliable (qPochhammerFactor (-a) (a * b)) :=
    (qPochhammer_converges (-a) (a * b) hab).multipliable
  have h2 : Multipliable (qPochhammerFactor (-b) (a * b)) :=
    (qPochhammer_converges (-b) (a * b) hab).multipliable
  have h3 : Multipliable (qPochhammerFactor (a * b) (a * b)) :=
    (qPochhammer_converges (a * b) (a * b) hab).multipliable
  rw [RNotes.Upstream.jacobiInfiniteProduct_eq_tprod_natFactor,
    ramanujanThetaProduct, qPochhammerInfinity, qPochhammerInfinity,
    qPochhammerInfinity]
  calc
    (∏' n : ℕ,
        RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n) =
        ∏' n : ℕ,
          (qPochhammerFactor (-a) (a * b) n *
            qPochhammerFactor (-b) (a * b) n) *
              qPochhammerFactor (a * b) (a * b) n := by
      apply tprod_congr
      intro n
      rw [jacobiProductNatFactor_eq_thetaProductFactor_of_sq a b r ha hb hr n]
    _ = ((∏' n : ℕ, qPochhammerFactor (-a) (a * b) n) *
          ∏' n : ℕ, qPochhammerFactor (-b) (a * b) n) *
            ∏' n : ℕ, qPochhammerFactor (a * b) (a * b) n := by
      rw [(h1.mul h2).tprod_mul h3, h1.tprod_mul h2]

/--
Jacobi's triple product in the direct `f(a,b)` notation, on the nondegenerate
locus.  Degenerate parameter formulas are kept separate.
-/
theorem ramanujanTheta_eq_thetaProduct
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b = ramanujanThetaProduct a b := by
  rcases IsAlgClosed.exists_pow_nat_eq (a * b) (by norm_num : 0 < 2) with
    ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hrnorm : ‖r‖ < 1 := by
    have hsq : ‖r‖ ^ 2 < 1 := by
      rw [← norm_pow, hr]
      exact hab
    have habs : |‖r‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg r)] using habs
  have hz : a / r ≠ 0 := div_ne_zero ha hr0
  calc
    ramanujanTheta a b = RNotes.Upstream.jacobiInfiniteSeries r (a / r) := by
      unfold ramanujanTheta RNotes.Upstream.jacobiInfiniteSeries
        RNotesQseries.PartI.Ch02.jacobiInfiniteSeries
      apply tsum_congr
      intro n
      exact thetaTerm_eq_jacobiTerm_of_sq a b r ha hb hr n
    _ = RNotes.Upstream.jacobiInfiniteProduct r (a / r) :=
      (RNotes.Upstream.jacobiTripleProduct r (a / r) hrnorm hz).symm
    _ = ramanujanThetaProduct a b :=
      jacobiInfiniteProduct_eq_thetaProduct_of_sq a b r ha hb hab hr

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Galois (translation) shift for Ramanujan's `f(a,b)` — Lemma 1.2.1

Berndt's Lemma 1.2.1 (the "translation" law used throughout the proof of
Entry 1.2.2):

```text
f(a,b) = a^{n(n+1)/2} b^{n(n-1)/2} f(a(ab)^n, b(ab)^{-n})
```

for every integer `n`.  Substituting the bilateral index `m ↦ m + n` shifts
the quadratic exponents and leaves the whole bilateral sum unchanged, up to
the monomial prefactor.  The identity is purely algebraic (it holds as an
identity of formal Laurent series); the shifted arguments use `zpow`, so the
statement carries the regular-locus condition `(a · b) ≠ 0`.

This file develops the triangular-exponent arithmetic that underlies the
shift: the union of the six regular-locus `ring_nf` lemmas and the two
`Int.ediv`-cleared identities that pin down the divided exponents.
-/

namespace RNotes

open Filter Topology

noncomputable section



/-- Clearing the denominator in the forward triangular exponent. -/
theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

/-- Clearing the denominator in the backward triangular exponent. -/
theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

/-- `T_f(m) − T_b(m) = m`: the two triangular exponents differ by the index. -/
theorem thetaForwardInteger_sub_backwardInteger (m : ℤ) :
    thetaForwardInteger m - thetaBackwardInteger m = m := by
  nlinarith [two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m]









/-! ## The translation shift (Lemma 1.2.1) — termwise and summed forms -/









end

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter03.RRThetaBridge

open RNotes
open Filter
open scoped Topology BigOperators

-- Chapter02 and Chapter03 both define cfTail; use qualified names
-- where they are relevant.
open RNotes.PartI.Chapter03 (G H poch)
open RNotes.PartI.Chapter03.Entry_3_2_2
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02 (S qPochR qPochR_pos qPochR_multipliable S_eq_of_tendsto)

private theorem norm_pow_lt_one' (q : ℂ) (hq : ‖q‖ < 1)
    (N : ℕ) (hN : N ≠ 0) : ‖q ^ N‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hN

private theorem abs_pow_lt_one' (q : ℝ) (hq : |q| < 1)
    (N : ℕ) (hN : N ≠ 0) : |q ^ N| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq hN

private theorem real_norm_disk (q : ℝ) (hq : |q| < 1) :
    ‖(q : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hq

/-! ## Jacobi theta functions, sign and normalization -/

/-- The signed bilateral theta function in direct f(a,b) notation. -/
noncomputable def thetaC (q σ : ℂ) (N j : ℕ) : ℂ :=
  ramanujanTheta (σ * q^j) (σ * q^(N-j))

/-- Integer exponent, matching the lattice's expo at 0<j<N. -/
def thetaExpo (N j : ℕ) (n : ℤ) : ℤ :=
  (j : ℤ) * thetaForwardInteger n +
    ((N : ℤ) - (j : ℤ)) * thetaBackwardInteger n

theorem twice_thetaExpo (N j : ℕ) (n : ℤ) :
    2 * thetaExpo N j n =
      (N : ℤ)*n^2 + (2*(j : ℤ)-(N : ℤ))*n := by
  unfold thetaExpo
  calc
    _ = (j : ℤ)*(2*thetaForwardInteger n) +
          ((N : ℤ)-(j : ℤ))*(2*thetaBackwardInteger n) := by ring
    _ = _ := by
      rw [two_mul_thetaForwardInteger, two_mul_thetaBackwardInteger]
      ring

private theorem sign_nonzero (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    σ ≠ 0 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num

private theorem signed_parameters_mul (q σ : ℂ) (N j : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    (σ*q^j)*(σ*q^(N-j)) = q^N := by
  have hss : σ*σ = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  calc
    (σ*q^j)*(σ*q^(N-j)) =
        (σ*σ)*(q^j*q^(N-j)) := by ring
    _ = q^N := by rw [hss, one_mul, ← pow_add, Nat.add_sub_of_le hj]

/-- The exact series summand used by the lattice reindexing. -/
theorem thetaTerm_eq_zpow (q σ : ℂ) (N j : ℕ) (n : ℤ)
    (hq0 : q ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    ramanujanThetaTerm (σ*q^j) (σ*q^(N-j)) n =
      σ^n * q^(thetaExpo N j n) := by
  have hs0 := sign_nonzero σ hσ
  have hs2 : σ^(2 : ℤ) = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  let a := thetaForwardInteger n
  let b := thetaBackwardInteger n
  have hab : a+b = n+2*b := by
    dsimp [a,b]
    have h := thetaForwardInteger_sub_backwardInteger n
    omega
  have hsign : σ^(a+b) = σ^n := by
    rw [hab, zpow_add₀ hs0, zpow_mul, hs2, one_zpow, mul_one]
  have hqj : (q^j)^a = q^((j : ℤ)*a) := by
    rw [zpow_mul, zpow_natCast]
  have hqk : (q^(N-j))^b = q^(((N : ℤ)-(j : ℤ))*b) := by
    have hcast : ((N-j : ℕ) : ℤ) = (N : ℤ)-(j : ℤ) := by
      exact Int.ofNat_sub hj
    rw [← hcast, zpow_mul, zpow_natCast]
  calc
    ramanujanThetaTerm (σ*q^j) (σ*q^(N-j)) n =
        (σ*q^j)^a * (σ*q^(N-j))^b := by
      unfold ramanujanThetaTerm
      dsimp [a,b]
      rw [← thetaForwardExponent_cast n, ← thetaBackwardExponent_cast n]
      simp only [zpow_natCast]
    _ = σ^(a+b) * q^(thetaExpo N j n) := by
      rw [mul_zpow, mul_zpow, hqj, hqk]
      change (σ^a*q^((j : ℤ)*a)) *
          (σ^b*q^(((N : ℤ)-(j : ℤ))*b)) =
        σ^(a+b) * q^((j : ℤ)*a+((N : ℤ)-(j : ℤ))*b)
      rw [zpow_add₀ hs0, zpow_add₀ hq0]
      ring
    _ = σ^n * q^(thetaExpo N j n) := by rw [hsign]

theorem thetaC_eq_tsum (q σ : ℂ) (N j : ℕ)
    (hq0 : q ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    thetaC q σ N j = ∑' n : ℤ, σ^n*q^(thetaExpo N j n) := by
  unfold thetaC ramanujanTheta
  exact tsum_congr (fun n => thetaTerm_eq_zpow q σ N j n hq0 hσ hj)



/-- Jacobi triple product with the signs and base used by the degree-two lattice. -/
theorem thetaC_eq_product (q σ : ℂ) (N j : ℕ)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) (hN : N ≠ 0) (hj : j ≤ N) :
    thetaC q σ N j =
      poch (-σ*q^j) (q^N) * poch (-σ*q^(N-j)) (q^N) *
        poch (q^N) (q^N) := by
  have hs := sign_nonzero σ hσ
  have ha : σ*q^j ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hq0)
  have hb : σ*q^(N-j) ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hq0)
  have hp := signed_parameters_mul q σ N j hσ hj
  have hn : ‖(σ*q^j)*(σ*q^(N-j))‖ < 1 := by
    rw [hp]
    exact norm_pow_lt_one' q hq N hN
  unfold thetaC
  rw [ramanujanTheta_eq_thetaProduct _ _ ha hb hn,
      ramanujanThetaProduct, hp]
  simp only [neg_mul]

/-! ## Product transport through the real embedding -/

/-- A convergent real q-Pochhammer product has the same complex value.
No nonvanishing of individual factors is needed for this cast. -/
theorem qPochR_cast (a q : ℝ) (hq : |q| < 1) :
    (qPochR a q : ℂ) = poch (a : ℂ) (q : ℂ) := by
  have hm := (qPochR_multipliable a q hq).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    (qPochR a q : ℂ) =
        ∏' n : ℕ, Complex.ofRealHom (1-a*q^n) := by
      exact hm
    _ = poch (a : ℂ) (q : ℂ) := by
      unfold poch qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow]





/-! ## The RR unit product from Entry 3.2.2 and the actual CF convergence -/

noncomputable def rrUnitC (q : ℂ) : ℂ :=
  (poch q (q^5) * poch (q^4) (q^5)) /
    (poch (q^2) (q^5) * poch (q^3) (q^5))

/-- Same expression as RRUnitBridge.rrUnit in the existing real file. -/
noncomputable def rrUnitR (q : ℝ) : ℝ :=
  (qPochR q (q^5) * qPochR (q^4) (q^5)) /
    (qPochR (q^2) (q^5) * qPochR (q^3) (q^5))

theorem H_div_G_eq_rrUnitC (q : ℂ) (hq : ‖q‖ < 1) :
    H q / G q = rrUnitC q := by
  rw [entry_3_2_2_H q hq, entry_3_2_2_G q hq, rrUnitC]
  -- In a field, (1/B)/(1/A)=A/B, even as a totalized identity.
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring



theorem rrUnitR_cast (q : ℝ) (hq : |q| < 1) :
    (rrUnitR q : ℂ) = rrUnitC (q : ℂ) := by
  have h5 := abs_pow_lt_one' q hq 5 (by decide)
  have h1 := qPochR_cast q (q^5) h5
  have h2 := qPochR_cast (q^2) (q^5) h5
  have h3 := qPochR_cast (q^3) (q^5) h5
  have h4 := qPochR_cast (q^4) (q^5) h5
  push_cast at h1 h2 h3 h4
  unfold rrUnitR rrUnitC
  push_cast
  rw [h1,h2,h3,h4]

theorem H_div_G_ofReal_eq_rrUnit (q : ℝ) (hq : |q| < 1) :
    H (q : ℂ) / G (q : ℂ) = (rrUnitR q : ℂ) := by
  rw [H_div_G_eq_rrUnitC (q : ℂ) (real_norm_disk q hq),
      rrUnitR_cast q hq]

theorem rrUnitR_pos (q : ℝ) (hq : |q| < 1) :
    0 < rrUnitR q := by
  have h5 := abs_pow_lt_one' q hq 5 (by decide)
  exact div_pos
    (mul_pos (qPochR_pos q (q^5) hq h5)
      (qPochR_pos (q^4) (q^5)
        (abs_pow_lt_one' q hq 4 (by decide)) h5))
    (mul_pos (qPochR_pos (q^2) (q^5)
        (abs_pow_lt_one' q hq 2 (by decide)) h5)
      (qPochR_pos (q^3) (q^5)
        (abs_pow_lt_one' q hq 3 (by decide)) h5))



/-- Signed real fifth-root normalization, using srApprox. -/
theorem S_eq_rrUnit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    S q = q^((1 : ℝ)/5) * rrUnitR (-q) := by
  have habs : |-q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hprod := H_div_G_ofReal_eq_rrUnit (-q) habs
  rw [Complex.ofReal_neg] at hprod
  have hs := S_eq_of_tendsto
    (srApprox_tendsto_real_H_div_G q hq0 hq1)
  rw [hprod, Complex.ofReal_re] at hs
  exact hs



/-! ## Theta quotient for the RR unit -/





/-! ## Exact hTheta pair consumed by Entry_3_2_10 -/









end RNotes.PartI.Chapter03.RRThetaBridge

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 59
(one-based PDF page 69); lost notebook p. 46.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.01-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.1. We have
      S(e^{-π√3}) = (-(3+√5) + √(6(5+√5)))/4.   (2.2.1)

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q) - RHS = 5.7e-42`.  Verdict: TRUE.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_1_value`).
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_1

open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRThetaBridge
open Complex

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt 3)

/-- The printed value. -/
noncomputable def value : ℝ :=
  (-(3 + Real.sqrt 5) + Real.sqrt (6 * (5 + Real.sqrt 5))) / 4

noncomputable def gold : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def nome (t : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * t)

noncomputable def rrMod (t : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * t / 5) *
    rrUnitC (nome t)

noncomputable def halfCM (b : ℝ) : ℂ :=
  ((b : ℂ) + (Real.sqrt 3 : ℝ) * I) / 2

noncomputable def phase (b : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * I * (b : ℂ) / 5)

private theorem q0_pos : 0 < q₀ := Real.exp_pos _
private theorem q0_lt_one : q₀ < 1 := by
  unfold q₀
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num)))

private theorem q0_abs_neg : |-q₀| < 1 := by
  rw [abs_neg, abs_of_pos q0_pos]
  exact q0_lt_one

private theorem cm_im_pos : 0 < (halfCM 1).im := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold halfCM
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im,
    Complex.normSq] <;> linarith

private theorem cm_inversion : -1 / halfCM 1 = halfCM (-1) := by
  have hz : halfCM 1 ≠ 0 := by
    intro h
    have hp := cm_im_pos
    rw [h] at hp
    simp at hp
  have hs : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  apply (div_eq_iff hz).2
  calc
    (-1 : ℂ) = (-(1:ℂ) - ((Real.sqrt 3 : ℝ) : ℂ)^2) / 4 := by
      rw [hs]
      norm_num
    _ = halfCM (-1) * halfCM 1 := by
      unfold halfCM
      push_cast
      calc
        _ = (-1 + ((Real.sqrt 3 : ℝ) : ℂ)^2 * Complex.I ^ (2 : ℕ)) / 4 := by
          rw [Complex.I_sq] <;> ring
        _ = _ := by ring

private theorem cm_nome (b : ℝ)
    (hb : Complex.exp ((Real.pi : ℂ) * I * (b : ℂ)) = -1) :
    nome (halfCM b) = -(q₀ : ℂ) := by
  unfold nome halfCM
  have he : 2 * (Real.pi : ℂ) * I *
      (((b : ℂ) + (Real.sqrt 3 : ℝ) * I) / 2) =
      (Real.pi : ℂ) * I * (b : ℂ) +
        ((-Real.pi * Real.sqrt 3 : ℝ) : ℂ) := by
    push_cast
    calc
      _ = (Real.pi : ℂ)*I*(b : ℂ) +
          (Real.pi : ℂ)*((Real.sqrt 3 : ℝ) : ℂ)*(I*I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [he, Complex.exp_add, hb, ← Complex.ofReal_exp, neg_one_mul] <;> rfl

private theorem cm_prefactor (b : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * halfCM b / 5) =
      phase b * ((q₀ ^ ((1 : ℝ)/5) : ℝ) : ℂ) := by
  have he : 2 * (Real.pi : ℂ) * I * halfCM b / 5 =
      (Real.pi : ℂ)*I*(b : ℂ)/5 +
        ((-Real.pi * Real.sqrt 3 / 5 : ℝ) : ℂ) := by
    unfold halfCM
    push_cast
    calc
      _ = (Real.pi : ℂ)*I*(b : ℂ)/5 +
          (Real.pi : ℂ)*((Real.sqrt 3 : ℝ) : ℂ)*(I*I)/5 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hr : q₀ ^ ((1 : ℝ)/5) =
      Real.exp (-Real.pi * Real.sqrt 3 / 5) := by
    rw [Real.rpow_def_of_pos q0_pos, q₀, Real.log_exp]
    congr 1
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, hr] <;> rfl

private theorem cm_rr (b : ℝ)
    (hb : Complex.exp ((Real.pi : ℂ)*I*(b : ℂ)) = -1) :
    rrMod (halfCM b) = phase b * (S q₀ : ℂ) := by
  have hu := rrUnitR_cast (-q₀) q0_abs_neg
  rw [Complex.ofReal_neg] at hu
  rw [rrMod, cm_nome b hb, cm_prefactor b, ← hu,
      S_eq_rrUnit q₀ q0_pos q0_lt_one, Complex.ofReal_mul] <;> ring

private theorem exp_pi_sign_pos :
    Complex.exp ((Real.pi : ℂ)*I*((1:ℝ):ℂ)) = -1 := by
  simpa using Complex.exp_pi_mul_I

private theorem exp_pi_sign_neg :
    Complex.exp ((Real.pi : ℂ)*I*((-1:ℝ):ℂ)) = -1 := by
  rw [show (Real.pi : ℂ)*I*((-1:ℝ):ℂ) = -((Real.pi : ℂ)*I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem phase_mul : phase (-1) * phase 1 = 1 := by
  unfold phase
  rw [← Complex.exp_add]
  have h : (Real.pi : ℂ)*I*((-1:ℝ):ℂ)/5 +
      (Real.pi : ℂ)*I*((1:ℝ):ℂ)/5 = 0 := by push_cast; ring
  rw [h, Complex.exp_zero]

private theorem phase_re (b : ℝ) :
    (phase b).re = Real.cos (Real.pi*b/5) := by
  have h : (Real.pi : ℂ)*I*(b : ℂ)/5 =
      ((Real.pi*b/5 : ℝ) : ℂ)*I := by push_cast; ring
  unfold phase
  rw [h, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private theorem phase_sum_re :
    (phase 1).re + (phase (-1)).re = gold := by
  rw [phase_re, phase_re]
  rw [show Real.pi*1/5 = Real.pi/5 by ring,
      show Real.pi*(-1)/5 = -(Real.pi/5) by ring,
      Real.cos_neg, Real.cos_pi_div_five]
  unfold gold
  ring

/-- The final algebraic root selection, entirely real and independent
of analytic convergence. -/
theorem eq_value_of_quad (x : ℝ) (hx : 0 < x)
    (hquad : 2*x^2 + (3 + Real.sqrt 5)*x - 2 = 0) :
    x = value := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 :=
    Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (5:ℝ) := Real.sqrt_nonneg _
  let D := Real.sqrt (6 * (5 + Real.sqrt 5))
  have hD : D^2 = 6*(5+Real.sqrt 5) := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hsq : (4*x+3+Real.sqrt 5)^2 = D^2 := by
    nlinarith only [hs,hquad,hD]
  have hfact : (4*x+3+Real.sqrt 5-D) *
      (4*x+3+Real.sqrt 5+D) = 0 := by
    nlinarith only [hsq]
  have hplus : 0 < 4*x+3+Real.sqrt 5+D := by linarith
  have hz := (mul_eq_zero.mp hfact).resolve_right hplus.ne'
  unfold value
  change x = (-(3+Real.sqrt 5)+D)/4
  linarith

/-- The analytic interface to establish using the theta proof in §3.
Cross multiplication avoids requiring a separate proof that
gold + rrMod t is nonzero. -/
def RRModInversion : Prop :=
  ∀ t : ℂ, 0 < t.im →
    rrMod (-1/t) * ((gold : ℂ) + rrMod t) =
      1 - (gold : ℂ) * rrMod t

theorem cm_quadratic (hmod : RRModInversion) :
    2*(S q₀)^2 + (3+Real.sqrt 5)*S q₀ - 2 = 0 := by
  have h := hmod (halfCM 1) cm_im_pos
  rw [cm_inversion, cm_rr (-1) exp_pi_sign_neg,
      cm_rr 1 exp_pi_sign_pos] at h
  let x := S q₀
  change (phase (-1)*(x:ℂ)) *
    ((gold:ℂ)+phase 1*(x:ℂ)) =
    1-(gold:ℂ)*(phase 1*(x:ℂ)) at h
  have hc : (x:ℂ)^2 + (gold:ℂ) *
      (phase 1 + phase (-1)) * (x:ℂ) = 1 := by
    linear_combination h - (x:ℂ)^2 * phase_mul
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, zero_mul, mul_zero, sub_zero,
    Complex.one_re, pow_two] at hr
  rw [phase_sum_re] at hr
  have hg : gold^2 = (3+Real.sqrt 5)/2 := by
    unfold gold
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hr' : x^2 + gold^2*x = 1 := by nlinarith only [hr]
  rw [hg] at hr'
  change 2*x^2+(3+Real.sqrt 5)*x-2=0
  nlinarith only [hr']

theorem value_from_modular (hmod : RRModInversion) : S q₀ = value := by
  have hs : 0 < S q₀ := by
    rw [S_eq_rrUnit q₀ q0_pos q0_lt_one]
    exact mul_pos (Real.rpow_pos_of_pos q0_pos _)
      (rrUnitR_pos (-q₀) q0_abs_neg)
  exact eq_value_of_quad _ hs (cm_quadratic hmod)

theorem tendsto_from_modular (hmod : RRModInversion) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  rw [← value_from_modular hmod]
  exact (RRRealConvergence.srApprox_tendsto_S q₀ q0_pos q0_lt_one).1


/-! The two odd theta characteristics and their finite Fourier transform. -/

private noncomputable def rrCharTerm (t : ℂ) (k n : ℤ) : ℂ :=
  (-1 : ℂ)^n * Complex.exp
    ((Real.pi : ℂ)*I*t*(5*(n:ℂ)+(k:ℂ)/2)^2/5)

private noncomputable def rrChar (t : ℂ) (k : ℤ) : ℂ :=
  ∑' n : ℤ, rrCharTerm t k n

private theorem rrSign_exp (n : ℤ) :
    Complex.exp ((Real.pi : ℂ)*I*(n:ℂ)) = (-1:ℂ)^n := by
  rw [show (Real.pi : ℂ)*I*(n:ℂ) = (n:ℂ)*((Real.pi:ℂ)*I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem rrSign_neg (n : ℤ) : (-1:ℂ)^(-n) = (-1:ℂ)^n := by
  rw [zpow_neg, ← inv_zpow]
  norm_num

private theorem rrChar_neg (t : ℂ) (k : ℤ) : rrChar t (-k) = rrChar t k := by
  unfold rrChar
  calc
    _ = ∑' n : ℤ, rrCharTerm t (-k) (-n) :=
      ((Equiv.neg ℤ).tsum_eq (rrCharTerm t (-k))).symm
    _ = _ := by
      apply tsum_congr
      intro n
      unfold rrCharTerm
      rw [rrSign_neg]
      push_cast
      congr 1
      congr 1
      ring

private def rrFlip : ℤ ≃ ℤ where
  toFun n := -n-1
  invFun n := -n-1
  left_inv n := by
    change -(-n-1)-1 = n
    omega
  right_inv n := by
    change -(-n-1)-1 = n
    omega

private theorem rrChar_five_zero (t : ℂ) : rrChar t 5 = 0 := by
  have h : rrChar t 5 = -rrChar t 5 := by
    unfold rrChar
    calc
      _ = ∑' n : ℤ, rrCharTerm t 5 (rrFlip n) :=
        (rrFlip.tsum_eq (rrCharTerm t 5)).symm
      _ = ∑' n : ℤ, (-rrCharTerm t 5 n) := by
        apply tsum_congr
        intro n
        change rrCharTerm t 5 (-n-1) = -rrCharTerm t 5 n
        unfold rrCharTerm
        rw [show -n-1 = -n+(-1) by omega,
          zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), rrSign_neg]
        have he : (5*(((-n+(-1) : ℤ):ℂ))+((5:ℤ):ℂ)/2)^2 =
            (5*(n:ℂ)+((5:ℤ):ℂ)/2)^2 := by push_cast; ring
        rw [he]
        norm_num <;> ring
      _ = _ := tsum_neg
  linear_combination h / 2

private theorem rrChar_jacobi (t : ℂ) (k : ℤ) :
    rrChar t k = Complex.exp ((Real.pi:ℂ)*I*t*(k:ℂ)^2/20) *
      jacobiTheta₂ (1/2+(k:ℂ)*t/2) (5*t) := by
  unfold rrChar jacobiTheta₂
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold rrCharTerm jacobiTheta₂_term
  rw [← rrSign_exp n, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private noncomputable def rrDualTerm (t : ℂ) (k n : ℤ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*I*t*((n:ℂ)-1/2)^2/5 +
    (Real.pi:ℂ)*I*(k:ℂ)*((n:ℂ)-1/2)/5)

private theorem rrDual_jacobi (t : ℂ) (k n : ℤ) :
    rrDualTerm t k n =
      Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20) *
        jacobiTheta₂_term n (((k:ℂ)-t)/10) (t/5) := by
  unfold rrDualTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem rrDual_summable (t : ℂ) (ht : 0 < t.im) (k : ℤ) :
    Summable (rrDualTerm t k) := by
  have ht5 : 0 < (t/5).im := by
    rw [show t/5 = ((1/5:ℝ):ℂ)*t by push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
    exact mul_pos (by norm_num) ht
  have h := (summable_jacobiTheta₂_term_iff (((k:ℂ)-t)/10) (t/5)).2 ht5
  exact (h.mul_left (Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20))).congr
    (fun n => (rrDual_jacobi t k n).symm)

private def rrFiveLanes : Fin 5 × ℤ ≃ ℤ where
  toFun p := 5*p.2+(p.1.val:ℤ)-1
  invFun n := (⟨((n+1)%5).toNat, by
    have h0 := Int.emod_nonneg (n+1) (by norm_num : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (n+1) (by norm_num : (0:ℤ) < 5)
    omega⟩,(n+1)/5)
  left_inv := by
    rintro ⟨j,m⟩
    have hj : (j.val:ℤ) < 5 := by exact_mod_cast j.isLt
    apply Prod.ext
    · apply Fin.ext
      change ((5*m+(j.val:ℤ)-1+1)%5).toNat = j.val
      omega
    · change (5*m+(j.val:ℤ)-1+1)/5 = m
      omega
  right_inv := by
    intro n
    change 5*((n+1)/5)+((((n+1)%5).toNat:ℕ):ℤ)-1 = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (n+1) (by norm_num : (5:ℤ) ≠ 0))]
    omega

private noncomputable def rrPhase10 (k : ℤ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*I*(k:ℂ)/10)

private noncomputable def rrCoeff (k : ℤ) : ℂ :=
  rrPhase10 k + rrPhase10 (-k)

private theorem rrDual_lane (t : ℂ) (k : ℤ) (hk : k=1 ∨ k=3)
    (j : Fin 5) (m : ℤ) :
    rrDualTerm t k (rrFiveLanes (j,m)) =
      rrPhase10 (k*(2*(j.val:ℤ)-3)) *
        rrCharTerm t (2*(j.val:ℤ)-3) m := by
  change rrDualTerm t k (5*m+(j.val:ℤ)-1) = _
  have he :
      (Real.pi:ℂ)*I*t*((((5*m+(j.val:ℤ)-1:ℤ):ℂ))-1/2)^2/5 +
        (Real.pi:ℂ)*I*(k:ℂ)*((((5*m+(j.val:ℤ)-1:ℤ):ℂ))-1/2)/5 =
      ((Real.pi:ℂ)*I*((k*(2*(j.val:ℤ)-3):ℤ):ℂ)/10 +
        (Real.pi:ℂ)*I*((k*m:ℤ):ℂ)) +
        (Real.pi:ℂ)*I*t*(5*(m:ℂ)+((2*(j.val:ℤ)-3:ℤ):ℂ)/2)^2/5 := by
    push_cast
    ring
  unfold rrDualTerm rrPhase10 rrCharTerm
  rw [he, Complex.exp_add, Complex.exp_add, rrSign_exp]
  have hs : (-1:ℂ)^(k*m) = (-1:ℂ)^m := by
    rw [zpow_mul]
    rcases hk with rfl | rfl <;> norm_num
  rw [hs] <;> ring

private theorem rrDual_sum (t : ℂ) (ht : 0 < t.im)
    (k : ℤ) (hk : k=1 ∨ k=3) :
    (∑' n : ℤ, rrDualTerm t k n) =
      rrCoeff k*rrChar t 1 + rrCoeff (3*k)*rrChar t 3 := by
  classical
  let u : Fin 5 × ℤ → ℂ := fun p => rrDualTerm t k (rrFiveLanes p)
  have hu : Summable u := rrFiveLanes.summable_iff.mpr (rrDual_summable t ht k)
  have hn1 : rrChar t (-1) = rrChar t 1 := rrChar_neg t 1
  have hn3 : rrChar t (-3) = rrChar t 3 := rrChar_neg t 3
  have hz := rrChar_five_zero t
  calc
    _ = ∑' p : Fin 5 × ℤ, u p := (rrFiveLanes.tsum_eq (rrDualTerm t k)).symm
    _ = ∑ j : Fin 5, ∑' m : ℤ, u (j,m) := by
      rw [hu.tsum_prod, tsum_fintype]
    _ = ∑ j : Fin 5, rrPhase10 (k*(2*(j.val:ℤ)-3)) *
          rrChar t (2*(j.val:ℤ)-3) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold rrChar
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      exact rrDual_lane t k hk j m
    _ = _ := by
      rcases hk with rfl | rfl <;>
        norm_num [Fin.sum_univ_succ, rrCoeff, hn1, hn3, hz] <;> ring

private noncomputable def rrSFactor (t : ℂ) : ℂ :=
  1 / (-I * (5*(-1/t)))^(1/2:ℂ)

private theorem rrChar_transform (t : ℂ) (ht : 0 < t.im)
    (k : ℤ) (hk : k=1 ∨ k=3) :
    rrChar (-1/t) k = rrSFactor t *
      (rrCoeff k*rrChar t 1 + rrCoeff (3*k)*rrChar t 3) := by
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at ht
    exact (lt_irrefl 0) ht
  have hz : (1/2+(k:ℂ)*(-1/t)/2)/(5*(-1/t)) = ((k:ℂ)-t)/10 := by
    field_simp [ht0] <;> ring
  have ht' : -1/(5*(-1/t)) = t/5 := by field_simp [ht0] <;> ring
  have he : (Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20 +
      (-(Real.pi:ℂ)*I*(1/2+(k:ℂ)*(-1/t)/2)^2/(5*(-1/t))) =
        (Real.pi:ℂ)*I*(t-2*(k:ℂ))/20 := by
    field_simp [ht0] <;> ring
  calc
    rrChar (-1/t) k =
        Complex.exp ((Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20) *
          jacobiTheta₂ (1/2+(k:ℂ)*(-1/t)/2) (5*(-1/t)) :=
      rrChar_jacobi (-1/t) k
    _ = Complex.exp ((Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20) *
        (rrSFactor t *
          Complex.exp (-(Real.pi:ℂ)*I*(1/2+(k:ℂ)*(-1/t)/2)^2/(5*(-1/t))) *
          jacobiTheta₂ ((1/2+(k:ℂ)*(-1/t)/2)/(5*(-1/t)))
            (-1/(5*(-1/t)))) := by
      unfold rrSFactor
      rw [jacobiTheta₂_functional_equation (1/2+(k:ℂ)*(-1/t)/2) (5*(-1/t))]
    _ = rrSFactor t *
        (Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20) *
          jacobiTheta₂ (((k:ℂ)-t)/10) (t/5)) := by
      rw [← he, Complex.exp_add, hz, ht']
      ring
    _ = rrSFactor t * (∑' n : ℤ, rrDualTerm t k n) := by
      congr 1
      unfold jacobiTheta₂
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => (rrDual_jacobi t k n).symm)
    _ = _ := by rw [rrDual_sum t ht k hk]

private theorem rrCoeff_cos (k : ℤ) :
    rrCoeff k = 2*(Real.cos (Real.pi*(k:ℝ)/10):ℂ) := by
  unfold rrCoeff rrPhase10
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show (Real.pi:ℂ)*(k:ℂ)/10*I = (Real.pi:ℂ)*I*(k:ℂ)/10 by ring,
      show -((Real.pi:ℂ)*(k:ℂ)/10)*I =
        (Real.pi:ℂ)*I*(-(k:ℂ))/10 by ring]
  ring

private theorem rrCoeff_one_three : rrCoeff 1 = (gold:ℂ)*rrCoeff 3 := by
  let θ : ℝ := Real.pi/10
  have hc : 2*Real.cos θ^2-1 = (1+Real.sqrt 5)/4 := by
    rw [← Real.cos_two_mul, show 2*θ=Real.pi/5 by dsimp [θ]; ring,
      Real.cos_pi_div_five]
  have hg : gold^2-gold-1=0 := by
    unfold gold
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h3 : Real.cos (3*θ) = (gold-1)*Real.cos θ := by
    rw [Real.cos_three_mul]
    unfold gold
    linear_combination 2*Real.cos θ*hc
  have h : Real.cos θ = gold*Real.cos (3*θ) := by
    rw [h3]
    linear_combination -Real.cos θ*hg
  have hreal : 2*Real.cos (Real.pi*(1:ℝ)/10) =
      gold*(2*Real.cos (Real.pi*(3:ℝ)/10)) := by
    rw [show Real.pi*(1:ℝ)/10=θ by dsimp [θ]; ring,
      show Real.pi*(3:ℝ)/10=3*θ by dsimp [θ]; ring, h]
    ring
  rw [rrCoeff_cos, rrCoeff_cos]
  exact_mod_cast hreal

private theorem rrCoeff_nine : rrCoeff 9 = -rrCoeff 1 := by
  rw [rrCoeff_cos, rrCoeff_cos]
  norm_num only [Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show Real.pi*9/10=Real.pi-Real.pi/10 by ring,
    Real.cos_pi_sub, Complex.ofReal_neg]
  ring

private theorem rrNome_disk (t : ℂ) (ht : 0 < t.im) : ‖nome t‖ < 1 := by
  unfold nome
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have h : (2*(Real.pi:ℂ)*I*t).re = -2*Real.pi*t.im := by
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [h]
  exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) ht

private theorem rrChar_theta (t : ℂ) (j : ℕ) (hj : j ≤ 5) :
    rrChar t (2*(j:ℤ)-5) =
      Complex.exp ((Real.pi:ℂ)*I*t*((2*(j:ℤ)-5:ℤ):ℂ)^2/20) *
        thetaC (nome t) (-1) 5 j := by
  have hq : nome t ≠ 0 := Complex.exp_ne_zero _
  rw [thetaC_eq_tsum (nome t) (-1) 5 j hq (Or.inr rfl) hj, ← tsum_mul_left]
  unfold rrChar
  apply tsum_congr
  intro n
  unfold rrCharTerm
  have h := congrArg (fun a : ℤ => (a:ℂ)) (twice_thetaExpo 5 j n)
  push_cast at h
  have he :
      (Real.pi:ℂ)*I*t*(5*(n:ℂ)+((2*(j:ℤ)-5:ℤ):ℂ)/2)^2/5 =
      (Real.pi:ℂ)*I*t*((2*(j:ℤ)-5:ℤ):ℂ)^2/20 +
        (thetaExpo 5 j n:ℂ)*(2*(Real.pi:ℂ)*I*t) := by
    push_cast
    linear_combination -(Real.pi:ℂ)*I*t*h
  rw [he, Complex.exp_add, nome, ← Complex.exp_int_mul]
  ring

private theorem rrChar_ratio (t : ℂ) (ht : 0 < t.im) :
    rrChar t 1 ≠ 0 ∧ rrMod t*rrChar t 1 = rrChar t 3 := by
  let q := nome t
  let a := RNotes.qPochhammerInfinity q (q^5) *
    RNotes.qPochhammerInfinity (q^4) (q^5)
  let b := RNotes.qPochhammerInfinity (q^2) (q^5) *
    RNotes.qPochhammerInfinity (q^3) (q^5)
  let e := RNotes.qPochhammerInfinity (q^5) (q^5)
  have hq : ‖q‖ < 1 := rrNome_disk t ht
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hp (n : ℕ) (hn : n ≠ 0) : ‖q^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hn
  have hb : b ≠ 0 := mul_ne_zero
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (hp 2 (by decide)) (hp 5 (by decide)))
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (hp 3 (by decide)) (hp 5 (by decide)))
  have he : e ≠ 0 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (hp 5 (by decide)) (hp 5 (by decide))
  have hA : rrChar t 3 = Complex.exp ((Real.pi:ℂ)*I*t*9/20)*(a*e) := by
    rw [← rrChar_neg t 3]
    have h := rrChar_theta t 1 (by decide)
    norm_num at h
    rw [h]
    have hprod := thetaC_eq_product q (-1) 5 1 hq0 hq (Or.inr rfl)
      (by decide) (by decide)
    norm_num at hprod
    change Complex.exp ((Real.pi:ℂ)*I*t*9/20)*thetaC q (-1) 5 1 = _
    rw [hprod] <;> rfl
  have hB : rrChar t 1 = Complex.exp ((Real.pi:ℂ)*I*t/20)*(b*e) := by
    rw [← rrChar_neg t 1]
    have h := rrChar_theta t 2 (by decide)
    norm_num at h
    rw [h]
    have hprod := thetaC_eq_product q (-1) 5 2 hq0 hq (Or.inr rfl)
      (by decide) (by decide)
    norm_num at hprod
    change Complex.exp ((Real.pi:ℂ)*I*t/20)*thetaC q (-1) 5 2 = _
    rw [hprod] <;> rfl
  constructor
  · rw [hB]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hb he)
  · have hm : rrMod t = Complex.exp (2*(Real.pi:ℂ)*I*t/5)*(a/b) := rfl
    rw [hm, hA, hB]
    have hexp : Complex.exp (2*(Real.pi:ℂ)*I*t/5) *
        Complex.exp ((Real.pi:ℂ)*I*t/20) =
          Complex.exp ((Real.pi:ℂ)*I*t*9/20) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      _ = (Complex.exp (2*(Real.pi:ℂ)*I*t/5) *
          Complex.exp ((Real.pi:ℂ)*I*t/20))*(a*e) := by
        field_simp [hb] <;> ring
      _ = _ := by rw [hexp]


/-- Open: the modular input `RRModInversion` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem RRModInversion_axiom : RRModInversion := by
  intro t ht
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at ht
    exact (lt_irrefl 0) ht
  have hti : 0 < (-1/t).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos ht (Complex.normSq_pos.mpr ht0)
  obtain ⟨_, hr⟩ := rrChar_ratio t ht
  obtain ⟨hb, hr'⟩ := rrChar_ratio (-1/t) hti
  have h1 := rrChar_transform t ht 1 (Or.inl rfl)
  have h3 := rrChar_transform t ht 3 (Or.inr rfl)
  norm_num only [mul_one] at h1
  have h33 : (3:ℤ)*3=9 := by decide
  rw [h33, rrCoeff_nine, rrCoeff_one_three, ← hr] at h3
  rw [rrCoeff_one_three, ← hr] at h1
  apply mul_right_cancel₀ hb
  calc
    _ = (rrMod (-1/t)*rrChar (-1/t) 1)*((gold:ℂ)+rrMod t) := by ring
    _ = rrChar (-1/t) 3*((gold:ℂ)+rrMod t) := by rw [hr']
    _ = _ := by rw [h3,h1]; ring

/-- Entry 2.2.1: the approximants of `S(q₀)` converge to the printed value. -/
theorem entry_2_2_1 : Tendsto (srApprox q₀) atTop (nhds value) :=
  tendsto_from_modular RRModInversion_axiom

/-- Entry 2.2.1 for the limit value `S(q₀)`. -/
theorem entry_2_2_1_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_1


end RNotes.PartI.Chapter02.Entry_2_2_1

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_2_1`

Title: Explicit S evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.1, p. 59, eq. (2.2.1).
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_2_1.entry_2_2_1_value` (`S q₀ = value`, with `q₀`, `value` in the same namespace); convergence form `RNotes.PartI.Chapter02.Entry_2_2_1.entry_2_2_1`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: rnote's unconditional theorem rests on `RNotes.PartI.Chapter02.Entry_2_2_1.RRModInversion_axiom`, a declared `axiom` (and it is declared after its use in the file, so the module as written appears not to compile; unchecked, lake not run). The axiom-free result is the conditional `RNotes.PartI.Chapter02.Entry_2_2_1.value_from_modular` (hypothesis `RRModInversion`). An axiom-clean bridge needs a proof of `RRModInversion` first.
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: extra conjunct `0 ≤ 6 * (5 + Real.sqrt 5)` (elementary).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_2_1` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry221_poch_agree (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch q q n * (1 - q * q ^ n) = _
      rw [ih, pow_succ] <;> ring

private theorem entry221_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry221_poch_agree, pow_two]

private theorem entry221_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry221_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt (3)))) : ℂ))) ≠ 0 ∧
    0 ≤ ((6 * (5 + Real.sqrt (5)))) ∧
    ch02SReal (Real.exp (((-Real.pi) * Real.sqrt (3)))) =
      (((-(3 + Real.sqrt (5))) + Real.sqrt ((6 * (5 + Real.sqrt (5))))) / 4) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_2_1.q₀
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi * Real.sqrt 3)
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi * Real.sqrt 3) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry221_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have hrad : 0 ≤ (6 * (5 + Real.sqrt 5) : ℝ) := by positivity
  have hS : ch02SReal q = RNotes.PartI.Chapter02.Entry_2_2_1.value := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry221_H_agree, entry221_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
      _ = RNotes.PartI.Chapter02.Entry_2_2_1.value :=
        RNotes.PartI.Chapter02.Entry_2_2_1.entry_2_2_1_value
  simpa only [q, RNotes.PartI.Chapter02.Entry_2_2_1.q₀,
    RNotes.PartI.Chapter02.Entry_2_2_1.value, Complex.ofReal_neg] using
    (And.intro hG (And.intro hrad hS))
