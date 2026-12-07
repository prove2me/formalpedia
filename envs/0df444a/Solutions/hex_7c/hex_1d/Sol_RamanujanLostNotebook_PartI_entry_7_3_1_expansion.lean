-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_1_expansion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T09:09:10.610871+00:00
-- url     : https://prove2.me/submissions/14e5b83b-42a0-4b68-b851-efd908fbd843

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_f8.hex_31.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi3
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_9c.hex_b7.Def_RamanujanLostNotebook_PartI_ch07_ch07MinusDenominator
import Definitions.hex_5a.hex_22.Def_RamanujanLostNotebook_PartI_ch07_ch07MinusNumerator
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_1_expansion`

Title: Continued fraction with all-orders even expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.1, p. 188, eq. (7.3.7).
Follows from: no unconditional rnote theorem. The matching statement def is `RNotes.PartI.Chapter07.Entry_7_3_1.part01LiteralStatement` (module `RNotes.PartI.Chapter07.Entry_7_3_1`); rnote proves it only conditionally, by `RNotes.PartI.Chapter07.Entry_7_3_1_Proof.part01LiteralStatement_of_components`, whose hypothesis `hmain` (some G with `HasEvenExpansion G` and `(3x)^(1/3) * continuedFraction x = Γ(1/3)/Γ(2/3) * exp(G x)` eventually as x tends to 0 from the right)
is exactly the analytic content of this node and is not proved in rnote.
Difference: rnote does not prove this node: the continued fraction to q-product identity and the all-orders even expansion are open there; only the coefficient values are proved.
Difference: continued fraction: platform `ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 3 x) v` (forward continuants, partial numerators -1, denominators 1 + e^(nx), eventual nonzero continuant denominators, complex limit); rnote `RNotes.PartI.Chapter07.Entry_7_3_1.continuedFraction x = limUnder atTop (fun n => 1 / tail x n 0)` (backward real tails of the same printed fraction). Agreement of the finite approximants is unchecked, and rnote's limUnder carries
no convergence claim, while the platform asserts convergence.
Difference: platform fixes G as `ch07OddG 3 ch07Chi3 x` (log of the character product `ch07Product` minus the log(3x) and log Gamma normalizations), so the node asserts that the continued fraction equals (q^2;q^3)∞/(q;q^3)∞ (hand computation from the definitions, unchecked) with q = e^(-x) for every x > 0, together with product convergence and positivity (`ch07PochConverges 3 x`); rnote's G is existential and its identity is needed only eventually as x tends to 0
from the right.
Difference: expansion indexing: platform sums n in `Finset.Icc 1 N` of `ch07Coefficient 3 ch07Chi3 (2n) * x^(2n)` with error o(x^(2N)) for N ≥ 1; rnote `RNotes.PartI.Chapter07.Entry_7_3_1.HasEvenExpansion` sums n in `Finset.range (N+1)` of `coefficient (2n+2) * x^(2n+2)` with error o(x^(2N+2)) for all N; the same family after N to N+1.
Difference: coefficient definitions differ in the zeta and L series as in `entry_7_3_1_a2`.
Difference: rnote's statement def also contains the three coefficient values; the node does not.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
-- The product and Lambert-series half of the analytic reduction.
-- All summations below are absolutely summable, not merely totalized tsums.
private lemma p731_factor_pos (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (j : ℕ) :
    0 < 1 - a * b ^ j := by
  have hle : a * b ^ j ≤ a * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le hb1.le) ha.le
  linarith

private lemma p731_hasProd_log (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) ∧
    HasProd (fun j : ℕ => (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j)
      ((Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) : ℝ) : ℂ) := by
  have hgeom : Summable (fun j : ℕ => a * b ^ j) :=
    (summable_geometric_of_lt_one hb.le hb1).mul_left a
  have hlog : Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable hgeom.neg
  have hr : HasProd (fun j : ℕ => 1 - a * b ^ j)
      (Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j))) :=
    Real.hasProd_of_hasSum_log (p731_factor_pos a b ha ha1 hb hb1) hlog.hasSum
  refine ⟨hlog, ?_⟩
  refine (hr.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j =
    ((1 - a * b ^ j : ℝ) : ℂ)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]

private lemma p731_poch_real (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (qPochInf (a : ℂ) (b : ℂ)).re =
      Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
  unfold qPochInf
  rw [(p731_hasProd_log a b ha ha1 hb hb1).2.tprod_eq, Complex.ofReal_re]

theorem entry_7_3_1_poch_converges (x : ℝ) (hx : 0 < x) :
    ch07PochConverges 3 x := by
  intro r hr
  have hr1 := (Finset.mem_Icc.mp hr).1
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ha : 0 < Real.exp (-(r : ℝ) * x) := Real.exp_pos _
  have ha1 : Real.exp (-(r : ℝ) * x) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hr0) hx)
  have hb : 0 < Real.exp (-(3 : ℝ) * x) := Real.exp_pos _
  have hb1 : Real.exp (-(3 : ℝ) * x) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hx)
  have hp := p731_hasProd_log _ _ ha ha1 hb hb1
  refine ⟨?_, ?_⟩
  · norm_num only [Nat.cast_ofNat]
    exact hp.2.multipliable
  · unfold ch07Poch
    norm_num only [Nat.cast_ofNat]
    rw [p731_poch_real _ _ ha ha1 hb hb1]
    exact Real.exp_pos _

-- Fubini for the log series; the nonnegative family provides actual
-- summability on the product of the two natural-number index sets.
private lemma p731_log_poch_lambert (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun m : ℕ => a ^ (m + 1) / ((m : ℝ) + 1) /
      (1 - b ^ (m + 1))) ∧
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
      ∑' m : ℕ, a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
  let f : ℕ → ℕ → ℝ := fun j m =>
    (a * b ^ j) ^ (m + 1) / ((m : ℝ) + 1)
  have hrow (j : ℕ) : HasSum (f j) (-Real.log (1 - a * b ^ j)) := by
    have hp : 0 < a * b ^ j := mul_pos ha (pow_pos hb j)
    have hlt : a * b ^ j < 1 := by
      linarith only [p731_factor_pos a b ha ha1 hb hb1 j]
    have habs : |a * b ^ j| < 1 := by rw [abs_of_pos hp]; exact hlt
    simpa only [f] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hf0 : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry f p := by
    rintro ⟨j,m⟩
    dsimp [Function.uncurry,f]
    positivity
  have hf : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hf0).2
    refine ⟨fun j => (hrow j).summable, ?_⟩
    have hlog := (p731_hasProd_log a b ha ha1 hb hb1).1.neg
    exact hlog.congr (fun j => (hrow j).tsum_eq.symm)
  have hcol (m : ℕ) : HasSum (fun j => f j m)
      (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    have hbpow : b ^ (m + 1) < 1 :=
      pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
    have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg hb.le (m + 1))
      hbpow).mul_left (a ^ (m + 1) / ((m : ℝ) + 1))
    have hs : HasSum
        (fun j : ℕ => (a ^ (m + 1) / ((m : ℝ) + 1)) * (b ^ (m + 1)) ^ j)
        (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      simpa only [div_eq_mul_inv] using hgeom
    refine hs.congr_fun ?_
    intro j
    dsimp [f]
    have he : (b ^ j) ^ (m + 1) = (b ^ (m + 1)) ^ j := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j (m + 1)]
    rw [mul_pow, he]
    ring
  have hf' : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hf.prod_symm
  have hcols : Summable (fun m : ℕ =>
      a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) :=
    (hf'.hasSum.prod_fiberwise hcol).summable
  refine ⟨hcols, ?_⟩
  calc
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
        -(∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
      rw [p731_poch_real a b ha ha1 hb hb1, Real.log_exp]
    _ = ∑' j : ℕ, -Real.log (1 - a * b ^ j) := by rw [tsum_neg]
    _ = ∑' j : ℕ, ∑' m : ℕ, f j m :=
      tsum_congr (fun j => (hrow j).tsum_eq.symm)
    _ = ∑' m : ℕ, ∑' j : ℕ, f j m := hf.tsum_comm.symm
    _ = _ := tsum_congr (fun m => (hcol m).tsum_eq)

private lemma p731_Icc : Finset.Icc (1 : ℕ) (3 - 1) = {1,2} := by decide

private lemma p731_product_ratio (x : ℝ) :
    ch07Product 3 ch07Chi3 x = ch07Poch 3 2 x / ch07Poch 3 1 x := by
  have h1 : ch07Chi3 1 = 1 := by norm_num [ch07Chi3]
  have h2 : ch07Chi3 2 = -1 := by norm_num [ch07Chi3]
  unfold ch07Product
  rw [p731_Icc, Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.prod_singleton, h1, h2, neg_neg]
  change (ch07Poch 3 1 x) ^ (-1 : ℝ) * (ch07Poch 3 2 x) ^ (1 : ℝ) =
    ch07Poch 3 2 x / ch07Poch 3 1 x
  rw [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm]

private lemma p731_exp_pow (x : ℝ) (r : ℕ) :
    Real.exp (-(r : ℝ) * x) = Real.exp (-x) ^ r := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma p731_kernel (t d : ℝ) (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d) :
    t / d / (1 - t ^ 3) - t ^ 2 / d / (1 - t ^ 3) =
      t / (1 + t + t ^ 2) / d := by
  have h1 : 1 - t ^ 3 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ ht.le ht1 (by norm_num : (3 : ℕ) ≠ 0))).ne'
  have h2 : 1 + t + t ^ 2 ≠ 0 := by positivity
  field_simp [h1,h2,hd.ne'] <;> ring

noncomputable def entry731Kernel (t : ℝ) : ℝ :=
  1 / (1 + 2 * Real.cosh t)

private lemma p731_kernel_exp (t : ℝ) :
    entry731Kernel t =
      Real.exp (-t) / (1 + Real.exp (-t) + Real.exp (-t) ^ 2) := by
  have hp : 0 < Real.exp (-t) := Real.exp_pos _
  have he : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hd : (1 + Real.exp (-t) + Real.exp (-t) ^ 2) / Real.exp (-t) =
      1 + 2 * Real.cosh t := by
    rw [Real.cosh_eq,he]
    field_simp [hp.ne'] <;> ring
  unfold entry731Kernel
  rw [← hd]
  simp only [div_eq_mul_inv, one_mul, mul_inv, inv_inv]
  ring

-- The precise positive-index Lambert expansion from the proposed reduction.
theorem entry_7_3_1_log_lambert (x : ℝ) (hx : 0 < x) :
    Summable (fun m : ℕ => entry731Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) ∧
    Real.log (ch07Product 3 ch07Chi3 x) =
      ∑' m : ℕ, entry731Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
  let q : ℝ := Real.exp (-x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq3 : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hP (r : ℕ) : ch07Poch 3 r x =
      (qPochInf ((q ^ r : ℝ) : ℂ) ((q ^ 3 : ℝ) : ℂ)).re := by
    unfold ch07Poch
    rw [p731_exp_pow x r, p731_exp_pow x 3]
  have hc := entry_7_3_1_poch_converges x hx
  have hp1 := (hc 1 (by decide)).2
  have hp2 := (hc 2 (by decide)).2
  have hL := p731_log_poch_lambert q (q ^ 3) hq0 hq1 (pow_pos hq0 3) hq3
  have hR := p731_log_poch_lambert (q ^ 2) (q ^ 3)
    (pow_pos hq0 2) hq2 (pow_pos hq0 3) hq3
  let f : ℕ → ℝ := fun m =>
    q ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1)) -
      (q ^ 2) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1))
  have hf (m : ℕ) : f m =
      entry731Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
    have h2 : (q ^ 2) ^ (m + 1) = (q ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (m + 1)]
    have h3 : (q ^ 3) ^ (m + 1) = (q ^ (m + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 (m + 1)]
    have ht : Real.exp (-(((m : ℝ) + 1) * x)) = q ^ (m + 1) := by
      rw [show -(((m : ℝ) + 1) * x) = -((m + 1 : ℕ) : ℝ) * x by
        push_cast; ring]
      exact p731_exp_pow x (m + 1)
    dsimp [f]
    rw [h2,h3,p731_kernel_exp,ht]
    exact p731_kernel _ _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by omega))
      (by positivity)
  have hs : Summable f := hL.1.sub hR.1
  refine ⟨hs.congr hf, ?_⟩
  rw [p731_product_ratio, Real.log_div hp2.ne' hp1.ne', hP 2, hP 1, pow_one]
  calc
    _ = (∑' m : ℕ, q ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1))) -
        (∑' m : ℕ, (q ^ 2) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1))) := by
      linarith only [hL.2,hR.2]
    _ = ∑' m : ℕ, f m := (hL.1.tsum_sub hR.1).symm
    _ = _ := tsum_congr hf

private lemma p731_moment : ch07Moment 3 ch07Chi3 1 = -1 := by
  unfold ch07Moment
  rw [p731_Icc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num [ch07Chi3]

private lemma p731_gamma_sum :
    (∑ r ∈ Finset.Icc 1 (3 - 1), ch07Chi3 r * Real.log (Real.Gamma ((r : ℝ) / 3))) =
      Real.log (Real.Gamma (1 / 3 : ℝ)) - Real.log (Real.Gamma (2 / 3 : ℝ)) := by
  rw [p731_Icc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num [ch07Chi3] <;> ring

private lemma p731_oddG_eq (x : ℝ) :
    ch07OddG 3 ch07Chi3 x =
      Real.log (ch07Product 3 ch07Chi3 x) + Real.log (3 * x) / 3 -
        (Real.log (Real.Gamma (1 / 3 : ℝ)) - Real.log (Real.Gamma (2 / 3 : ℝ))) := by
  unfold ch07OddG
  rw [p731_moment]
  norm_num only [Nat.cast_ofNat]
  rw [p731_gamma_sum]
  ring

theorem entry_7_3_1_oddG_lambert (x : ℝ) (hx : 0 < x) :
    ch07OddG 3 ch07Chi3 x =
      (∑' m : ℕ, entry731Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) +
        Real.log (3 * x) / 3 -
        (Real.log (Real.Gamma (1 / 3 : ℝ)) - Real.log (Real.Gamma (2 / 3 : ℝ))) := by
  rw [p731_oddG_eq, (entry_7_3_1_log_lambert x hx).2]

-- The specified normalization of the continued-fraction limit is exactly
-- the positive product, with no use of a q-gamma limit or of an expansion.
theorem entry_7_3_1_normalized_product (x : ℝ) (hx : 0 < x) :
    (Real.Gamma (1 / 3 : ℝ) / Real.Gamma (2 / 3 : ℝ)) *
      Real.exp (ch07OddG 3 ch07Chi3 x) / Real.rpow (3 * x) (1 / 3 : ℝ) =
      ch07Product 3 ch07Chi3 x := by
  have hA : 0 < Real.Gamma (1 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hB : 0 < Real.Gamma (2 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hz : 0 < 3 * x := by positivity
  have hP : 0 < ch07Product 3 ch07Chi3 x := by
    rw [p731_product_ratio]
    exact div_pos ((entry_7_3_1_poch_converges x hx) 2 (by decide)).2
      ((entry_7_3_1_poch_converges x hx) 1 (by decide)).2
  have he : Real.exp (Real.log (3 * x) / 3) = Real.rpow (3 * x) (1 / 3 : ℝ) := by
    change Real.exp (Real.log (3 * x) / 3) = (3 * x) ^ (1 / 3 : ℝ)
    rw [Real.rpow_def_of_pos hz]
    congr 1
    ring
  rw [p731_oddG_eq, Real.exp_sub, Real.exp_add, Real.exp_log hP, he,
    ← Real.log_div hA.ne' hB.ne', Real.exp_log (div_pos hA hB)]
  have hr : 0 < Real.rpow (3 * x) (1 / 3 : ℝ) := Real.rpow_pos_of_pos hz _
  field_simp [hA.ne',hB.ne',hr.ne'] <;> ring


-- Real forward continuants for the actual negative-unit numerators.
-- This does not identify their limit with the product.
private noncomputable def p731_realPQ (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1 + Real.exp x, Real.exp x)
  | n + 2 =>
    let u := p731_realPQ x (n + 1)
    let v := p731_realPQ x n
    let b := 1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)
    (b * u.1 - v.1, b * u.2 - v.2)

private noncomputable def p731_P (x : ℝ) (n : ℕ) : ℝ :=
  (p731_realPQ x n).1

private noncomputable def p731_Q (x : ℝ) (n : ℕ) : ℝ :=
  (p731_realPQ x n).2

private theorem p731_realPQ_cast (x : ℝ) (n : ℕ) :
    ch07Continuants ch07MinusNumerator (ch07MinusDenominator 3 x) n =
      ((p731_P x n : ℂ), (p731_Q x n : ℂ)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [ch07Continuants, p731_P, p731_Q, p731_realPQ]
  | one =>
    apply Prod.ext
    · simp [ch07Continuants, ch07MinusDenominator, ch07MinusNumerator,
        p731_P, p731_realPQ]
    · simp [ch07Continuants, ch07MinusDenominator, ch07MinusNumerator,
        p731_Q, p731_realPQ] <;> ring
  | more n ih0 ih1 =>
    rw [ch07Continuants, ih1, ih0]
    apply Prod.ext
    · change ((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x) : ℝ) : ℂ) *
        (p731_P x (n + 1) : ℂ) + (-1 : ℂ) * (p731_P x n : ℂ) =
        (((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)) *
          p731_P x (n + 1) - p731_P x n : ℝ) : ℂ)
      push_cast
      ring
    · change ((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x) : ℝ) : ℂ) *
        (p731_Q x (n + 1) : ℂ) + (-1 : ℂ) * (p731_Q x n : ℂ) =
        (((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)) *
          p731_Q x (n + 1) - p731_Q x n : ℝ) : ℂ)
      push_cast
      ring

-- The denominators grow by at least exp x at each forward step.
private theorem p731_Q_growth (x : ℝ) (hx : 0 < x) (n : ℕ) :
    1 ≤ p731_Q x n ∧ Real.exp x * p731_Q x n ≤ p731_Q x (n + 1) := by
  induction n with
  | zero =>
    change (1 : ℝ) ≤ 1 ∧ Real.exp x * 1 ≤ Real.exp x
    simp
  | succ n ih =>
    have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hmono : p731_Q x n ≤ p731_Q x (n + 1) := by
      calc
        p731_Q x n = 1 * p731_Q x n := by ring
        _ ≤ Real.exp x * p731_Q x n :=
          mul_le_mul_of_nonneg_right he.le (zero_le_one.trans ih.1)
        _ ≤ p731_Q x (n + 1) := ih.2
    have hQ : 1 ≤ p731_Q x (n + 1) := ih.1.trans hmono
    have hidx : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n + 2 by omega)
    have he' : Real.exp x ≤ Real.exp (((n + 2 : ℕ) : ℝ) * x) := by
      apply Real.exp_le_exp.mpr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hidx hx.le
    refine ⟨hQ, ?_⟩
    change Real.exp x * p731_Q x (n + 1) ≤
      (1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)) * p731_Q x (n + 1) -
        p731_Q x n
    calc
      _ ≤ Real.exp (((n + 2 : ℕ) : ℝ) * x) * p731_Q x (n + 1) :=
        mul_le_mul_of_nonneg_right he' (zero_le_one.trans hQ)
      _ ≤ _ := by nlinarith only [hmono]

private theorem p731_Q_pow_le (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (Real.exp x) ^ n ≤ p731_Q x n := by
  induction n with
  | zero => change (1 : ℝ) ≤ 1; exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos x).le).trans
      (p731_Q_growth x hx n).2

private theorem p731_Q_pos (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < p731_Q x n :=
  zero_lt_one.trans_le (p731_Q_growth x hx n).1

theorem entry_7_3_1_continuants_nonzero (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (ch07Continuants ch07MinusNumerator (ch07MinusDenominator 3 x) n).2 ≠ 0 := by
  rw [p731_realPQ_cast]
  change (p731_Q x n : ℂ) ≠ 0
  exact_mod_cast (p731_Q_pos x hx n).ne'

-- Because the partial numerator is -1, the forward Wronskian is +1
-- at every step (with the indicated orientation).
private theorem p731_wronskian (x : ℝ) (n : ℕ) :
    p731_P x (n + 1) * p731_Q x n -
      p731_P x n * p731_Q x (n + 1) = 1 := by
  induction n with
  | zero =>
    change (1 + Real.exp x) * 1 - 1 * Real.exp x = 1
    ring
  | succ n ih =>
    change
      ((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)) * p731_P x (n + 1) -
        p731_P x n) * p731_Q x (n + 1) -
      p731_P x (n + 1) *
        ((1 + Real.exp (((n + 2 : ℕ) : ℝ) * x)) * p731_Q x (n + 1) -
          p731_Q x n) = 1
    linear_combination ih

private theorem p731_convergent_step (x : ℝ) (hx : 0 < x) (n : ℕ) :
    p731_P x (n + 1) / p731_Q x (n + 1) -
      p731_P x n / p731_Q x n =
        1 / (p731_Q x (n + 1) * p731_Q x n) := by
  calc
    _ = (p731_P x (n + 1) * p731_Q x n -
        p731_P x n * p731_Q x (n + 1)) /
        (p731_Q x (n + 1) * p731_Q x n) := by
      field_simp [(p731_Q_pos x hx n).ne', (p731_Q_pos x hx (n + 1)).ne'] <;>
        ring
    _ = _ := by rw [p731_wronskian]

-- Absolute summability of consecutive increments yields ordinary
-- convergence of all forward convergents, not just a limUnder value.
theorem entry_7_3_1_cf_exists (x : ℝ) (hx : 0 < x) :
    ∃ v : ℝ, ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 3 x) (v : ℂ) := by
  let f : ℕ → ℝ := fun n => p731_P x n / p731_Q x n
  let r : ℝ := Real.exp (-x)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hdist (n : ℕ) : dist (f n) (f n.succ) ≤ r ^ n := by
    have hstep : f (n + 1) - f n =
        1 / (p731_Q x (n + 1) * p731_Q x n) :=
      p731_convergent_step x hx n
    have hnon : 0 ≤ f (n + 1) - f n := by
      rw [hstep]
      exact div_nonneg zero_le_one (mul_nonneg
        (p731_Q_pos x hx (n + 1)).le (p731_Q_pos x hx n).le)
    have hden : (Real.exp x) ^ n ≤ p731_Q x (n + 1) * p731_Q x n := by
      calc
        _ ≤ p731_Q x n := p731_Q_pow_le x hx n
        _ = 1 * p731_Q x n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (p731_Q_growth x hx (n + 1)).1
          (p731_Q_pos x hx n).le
    rw [dist_comm, Real.dist_eq]
    change |f (n + 1) - f n| ≤ r ^ n
    rw [abs_of_nonneg hnon, hstep]
    calc
      _ ≤ 1 / (Real.exp x) ^ n :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos (Real.exp_pos x) n) hden
      _ = r ^ n := by
        dsimp only [r]
        rw [Real.exp_neg, inv_pow, one_div]
  have hcauchy : CauchySeq f :=
    cauchySeq_of_dist_le_of_summable (fun n => r ^ n) hdist
      (summable_geometric_of_lt_one hr0.le hr1)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v, ?_⟩
  unfold ch07CFConverges
  constructor
  · exact Filter.Eventually.of_forall (entry_7_3_1_continuants_nonzero x hx)
  · have hfun : ch07Convergent ch07MinusNumerator (ch07MinusDenominator 3 x) =
        fun n => (f n : ℂ) := by
      funext n
      unfold ch07Convergent
      rw [p731_realPQ_cast]
      change (p731_P x n : ℂ) / (p731_Q x n : ℂ) =
        ((p731_P x n / p731_Q x n : ℝ) : ℂ)
      exact (Complex.ofReal_div _ _).symm
    rw [hfun]
    have hcont : Tendsto (fun t : ℝ => (t : ℂ)) (nhds v) (nhds (v : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    exact hcont.comp hv


-- Constant term via finite-product squeezing, and the exact differentiated
-- Lambert series. These arguments use only the committed product lemmas.
noncomputable section
open Set Topology

private def p731LogP (a b : ℝ) : ℝ :=
  Real.log (qPochInf (a : ℂ) (b : ℂ)).re

private theorem p731LogP_eq (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    p731LogP a b = ∑' j : ℕ, Real.log (1 - a * b ^ j) := by
  unfold p731LogP
  rw [p731_poch_real a b ha ha1 hb hb1, Real.log_exp]

private theorem p731LogP_split (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (M : ℕ) :
    p731LogP a b =
      (∑ j ∈ Finset.range M, Real.log (1 - a * b ^ j)) +
      p731LogP (a * b ^ M) b := by
  have haM : 0 < a * b ^ M := mul_pos ha (pow_pos hb M)
  have haM1 : a * b ^ M < 1 :=
    (mul_le_of_le_one_right ha.le (pow_le_one₀ hb.le hb1.le)).trans_lt ha1
  rw [p731LogP_eq a b ha ha1 hb hb1, p731LogP_eq _ b haM haM1 hb hb1]
  have h := (p731_hasProd_log a b ha ha1 hb hb1).1.sum_add_tsum_nat_add M
  have he : (∑' j : ℕ, Real.log (1 - a * b ^ (j + M))) =
      ∑' j : ℕ, Real.log (1 - (a * b ^ M) * b ^ j) := by
    apply tsum_congr
    intro j
    rw [pow_add]
    congr 1 <;> ring
  rw [he] at h
  exact h.symm

private theorem p731_disk_pow (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : q ^ n < 1 :=
  pow_lt_one₀ hq.le hq1 hn

-- The same Lambert kernel, with an extra geometric multiplier w^(m+1).
private theorem p731_shifted_lambert (q w : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    Summable (fun m : ℕ => w ^ (m + 1) *
      (q ^ (m + 1) / (1 + q ^ (m + 1) + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1)) ∧
    p731LogP (q ^ 2 * w) (q ^ 3) - p731LogP (q * w) (q ^ 3) =
      ∑' m : ℕ, w ^ (m + 1) *
        (q ^ (m + 1) / (1 + q ^ (m + 1) + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) := by
  have h2 := p731_disk_pow q hq hq1 2 (by decide)
  have h3 := p731_disk_pow q hq hq1 3 (by decide)
  have hqw : q * w < 1 := (mul_le_of_le_one_right hq.le hw1).trans_lt hq1
  have hq2w : q ^ 2 * w < 1 :=
    (mul_le_of_le_one_right (pow_nonneg hq.le 2) hw1).trans_lt h2
  have hL := p731_log_poch_lambert (q * w) (q ^ 3)
    (mul_pos hq hw) hqw (pow_pos hq 3) h3
  have hR := p731_log_poch_lambert (q ^ 2 * w) (q ^ 3)
    (mul_pos (pow_pos hq 2) hw) hq2w (pow_pos hq 3) h3
  let f : ℕ → ℝ := fun m =>
    (q * w) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1)) -
      (q ^ 2 * w) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 3) ^ (m + 1))
  have hf (m : ℕ) : f m =
      w ^ (m + 1) *
        (q ^ (m + 1) / (1 + q ^ (m + 1) + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) := by
    have he2 : (q ^ 2) ^ (m + 1) = (q ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (m + 1)]
    have he3 : (q ^ 3) ^ (m + 1) = (q ^ (m + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 (m + 1)]
    dsimp only [f]
    simp only [mul_pow, he2, he3]
    calc
      _ = w ^ (m + 1) *
          (q ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ (m + 1)) ^ 3) -
            (q ^ (m + 1)) ^ 2 / ((m : ℝ) + 1) / (1 - (q ^ (m + 1)) ^ 3)) := by ring
      _ = _ := by
        rw [p731_kernel _ _ (pow_pos hq _) (p731_disk_pow q hq hq1 _
          (by omega : m + 1 ≠ 0)) (by positivity)]
        ring
  have hs : Summable f := hL.1.sub hR.1
  refine ⟨hs.congr hf, ?_⟩
  calc
    _ = (∑' m : ℕ, (q * w) ^ (m + 1) / ((m : ℝ) + 1) /
          (1 - (q ^ 3) ^ (m + 1))) -
        (∑' m : ℕ, (q ^ 2 * w) ^ (m + 1) / ((m : ℝ) + 1) /
          (1 - (q ^ 3) ^ (m + 1))) := by
      unfold p731LogP
      linarith only [hL.2,hR.2]
    _ = ∑' m : ℕ, f m := (hL.1.tsum_sub hR.1).symm
    _ = _ := tsum_congr hf

private theorem p731_kernel_bounds (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    t / 3 ≤ t / (1 + t + t ^ 2) ∧ t / (1 + t + t ^ 2) ≤ 1 / 3 := by
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hd : 0 < 1 + t + t ^ 2 := by positivity
  constructor
  · exact div_le_div_of_nonneg_left ht.le hd (by linarith only [ht1,ht2])
  · apply (div_le_div_iff₀ hd (by norm_num : (0:ℝ) < 3)).2
    nlinarith only [sq_nonneg (t - 1)]

private theorem p731_shifted_bounds (q w : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    -Real.log (1 - q * w) / 3 ≤
      p731LogP (q ^ 2 * w) (q ^ 3) - p731LogP (q * w) (q ^ 3) ∧
    p731LogP (q ^ 2 * w) (q ^ 3) - p731LogP (q * w) (q ^ 3) ≤
      -Real.log (1 - w) / 3 := by
  have h := p731_shifted_lambert q w hq hq1 hw hw1.le
  have hqw : |q * w| < 1 := by
    rw [abs_of_pos (mul_pos hq hw)]
    exact (mul_le_of_le_one_right hq.le hw1.le).trans_lt hq1
  have habs : |w| < 1 := by rwa [abs_of_pos hw]
  have hL : HasSum (fun m : ℕ => (q * w) ^ (m + 1) / ((m : ℝ) + 1) / 3)
      (-Real.log (1 - q * w) / 3) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Real.hasSum_pow_div_log_of_abs_lt_one hqw).div_const (3 : ℝ)
  have hU : HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℝ) + 1) / 3)
      (-Real.log (1 - w) / 3) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const (3 : ℝ)
  let f : ℕ → ℝ := fun m => w ^ (m + 1) *
      (q ^ (m + 1) / (1 + q ^ (m + 1) + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1)
  have hb (m : ℕ) :
      (q * w) ^ (m + 1) / ((m : ℝ) + 1) / 3 ≤ f m ∧
      f m ≤ w ^ (m + 1) / ((m : ℝ) + 1) / 3 := by
    let t := q ^ (m + 1)
    have ht : 0 < t := pow_pos hq _
    have ht1 : t ≤ 1 := pow_le_one₀ hq.le hq1.le
    have hB := p731_kernel_bounds t ht ht1
    have hd : 0 < (m : ℝ) + 1 := by positivity
    change _ ≤ w ^ (m + 1) * (t / (1 + t + t ^ 2)) / ((m : ℝ) + 1) ∧
      w ^ (m + 1) * (t / (1 + t + t ^ 2)) / ((m : ℝ) + 1) ≤ _
    constructor
    · calc
        _ = w ^ (m + 1) * (t / 3) / ((m : ℝ) + 1) := by
          rw [mul_pow]
          dsimp only [t]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB.1 (pow_nonneg hw.le _)) hd.le
    · calc
        _ ≤ w ^ (m + 1) * (1 / 3) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB.2 (pow_nonneg hw.le _)) hd.le
        _ = _ := by ring
  have hf : Summable f := h.1
  have he : p731LogP (q ^ 2 * w) (q ^ 3) - p731LogP (q * w) (q ^ 3) =
      ∑' m : ℕ, f m := h.2
  have hl := hL.summable.tsum_le_tsum (fun m => (hb m).1) hf
  have hu := hf.tsum_le_tsum (fun m => (hb m).2) hU.summable
  rw [hL.tsum_eq, ← he] at hl
  rw [hU.tsum_eq, ← he] at hu
  exact ⟨hl,hu⟩

private def p731Prefix (q : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, (Real.log (1 - q ^ 2 * (q ^ 3) ^ j) -
    Real.log (1 - q * (q ^ 3) ^ j))

private theorem p731_log_product_split (x : ℝ) (hx : 0 < x) (M : ℕ) :
    Real.log (ch07Product 3 ch07Chi3 x) =
      p731Prefix (Real.exp (-x)) M +
        (p731LogP (Real.exp (-x) ^ 2 * (Real.exp (-x) ^ 3) ^ M)
          (Real.exp (-x) ^ 3) -
         p731LogP (Real.exp (-x) * (Real.exp (-x) ^ 3) ^ M)
          (Real.exp (-x) ^ 3)) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 := p731_disk_pow q hq hq1 2 (by decide)
  have h3 := p731_disk_pow q hq hq1 3 (by decide)
  have hP (r : ℕ) : ch07Poch 3 r x =
      (qPochInf ((q ^ r : ℝ) : ℂ) ((q ^ 3 : ℝ) : ℂ)).re := by
    unfold ch07Poch
    rw [p731_exp_pow x r,p731_exp_pow x 3]
  have hc := entry_7_3_1_poch_converges x hx
  rw [p731_product_ratio, Real.log_div (hc 2 (by decide)).2.ne' (hc 1 (by decide)).2.ne',
    hP 2,hP 1,pow_one]
  change p731LogP (q ^ 2) (q ^ 3) - p731LogP q (q ^ 3) = _
  rw [p731LogP_split (q ^ 2) (q ^ 3) (pow_pos hq 2) h2 (pow_pos hq 3) h3 M,
    p731LogP_split q (q ^ 3) hq hq1 (pow_pos hq 3) h3 M]
  unfold p731Prefix
  change _ = (∑ j ∈ Finset.range M, (Real.log (1 - q ^ 2 * (q ^ 3) ^ j) -
    Real.log (1 - q * (q ^ 3) ^ j))) + _
  rw [Finset.sum_sub_distrib]
  ring

private theorem p731_exp_shift (x : ℝ) (r j : ℕ) :
    Real.exp (-x) ^ r * (Real.exp (-x) ^ 3) ^ j =
      Real.exp (-((r : ℝ) + 3 * (j : ℝ)) * x) := by
  rw [← pow_mul, ← pow_add, ← p731_exp_pow x (r + 3 * j)]
  congr 1
  push_cast
  ring

private def p731GammaDiff : ℝ :=
  Real.log (Real.Gamma (1 / 3 : ℝ)) - Real.log (Real.Gamma (2 / 3 : ℝ))

private def p731Bracket (r : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  p731Prefix (Real.exp (-x)) (N + 1) +
    (Real.log (3 * x) -
      Real.log (1 - Real.exp (-(3 * ((N : ℝ) + 1) + r) * x))) / 3 -
    p731GammaDiff

private theorem p731_bracket (N : ℕ) (x : ℝ) (hx : 0 < x) :
    p731Bracket 1 N x ≤ ch07OddG 3 ch07Chi3 x ∧
      ch07OddG 3 ch07Chi3 x ≤ p731Bracket 0 N x := by
  let q := Real.exp (-x)
  let w := (q ^ 3) ^ (N + 1)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h3 := p731_disk_pow q hq hq1 3 (by decide)
  have hw : 0 < w := pow_pos (pow_pos hq 3) _
  have hw1 : w < 1 := pow_lt_one₀ (pow_nonneg hq.le 3) h3 (by omega)
  have hb := p731_shifted_bounds q w hq hq1 hw hw1
  have hEw : w = Real.exp (-(3 * ((N : ℝ) + 1) + 0) * x) := by
    have he := p731_exp_shift x 0 (N + 1)
    simpa only [q,w,pow_zero,one_mul,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
      zero_add,add_zero] using he
  have hEqw : q * w = Real.exp (-(3 * ((N : ℝ) + 1) + 1) * x) := by
    have he := p731_exp_shift x 1 (N + 1)
    simp only [pow_one,Nat.cast_one,Nat.cast_add] at he
    change Real.exp (-x) * (Real.exp (-x) ^ 3) ^ (N + 1) = _
    rw [he]
    congr 1
    ring
  rw [p731_oddG_eq,p731_log_product_split x hx (N + 1)]
  unfold p731Bracket p731GammaDiff
  rw [← hEqw, ← hEw]
  dsimp only [q,w] at hb ⊢
  exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

private theorem p731_gap_limit (c : ℝ) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-c * x)) / x)
      (nhdsWithin 0 (Ioi 0)) (nhds c) := by
  have hlin : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * (0 : ℝ))).comp 0 hlin
  have hgap : HasDerivAt (fun x : ℝ => 1 - Real.exp (-c * x)) c 0 := by
    simpa using hexp.const_sub (1 : ℝ)
  simpa only [zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,
    div_eq_mul_inv,mul_comm] using hgap.tendsto_slope_zero_right

private theorem p731_gap_pos (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - Real.exp (-c * x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx))

private theorem p731_log_gap_ratio (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-c * x)) -
      Real.log (1 - Real.exp (-d * x)))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.log c - Real.log d)) := by
  have hC := (Real.continuousAt_log hc.ne').tendsto.comp (p731_gap_limit c)
  have hD := (Real.continuousAt_log hd.ne').tendsto.comp (p731_gap_limit d)
  apply (hC.sub hD).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change Real.log ((1 - Real.exp (-c * x)) / x) -
    Real.log ((1 - Real.exp (-d * x)) / x) = _
  rw [Real.log_div (p731_gap_pos c x hc hx').ne' hx'.ne',
    Real.log_div (p731_gap_pos d x hd hx').ne' hx'.ne']
  ring

private theorem p731_log_scale_gap (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Real.log (3 * x) -
      Real.log (1 - Real.exp (-c * x))) / 3)
      (nhdsWithin 0 (Ioi 0)) (nhds ((Real.log 3 - Real.log c) / 3)) := by
  have hC := (Real.continuousAt_log hc.ne').tendsto.comp (p731_gap_limit c)
  have h3 : Tendsto (fun _ : ℝ => Real.log 3) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.log 3)) := tendsto_const_nhds
  apply ((h3.sub hC).div_const 3).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change (Real.log 3 - Real.log ((1 - Real.exp (-c * x)) / x)) / 3 =
    (Real.log (3 * x) - Real.log (1 - Real.exp (-c * x))) / 3
  rw [Real.log_div (p731_gap_pos c x hc hx').ne' hx'.ne',
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx'.ne']
  ring

private def p731PrefixLim (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, (Real.log (2 + 3 * (j : ℝ)) -
    Real.log (1 + 3 * (j : ℝ)))

private theorem p731_prefix_limit (M : ℕ) :
    Tendsto (fun x : ℝ => p731Prefix (Real.exp (-x)) M)
      (nhdsWithin 0 (Ioi 0)) (nhds (p731PrefixLim M)) := by
  unfold p731Prefix p731PrefixLim
  apply tendsto_finsetSum
  intro j hj
  have h := p731_log_gap_ratio (2 + 3 * (j : ℝ)) (1 + 3 * (j : ℝ))
    (by positivity) (by positivity)
  apply h.congr'
  filter_upwards with x
  have he : Real.exp (-x) * (Real.exp (-x) ^ 3) ^ j =
      Real.exp (-(1 + 3 * (j : ℝ)) * x) := by
    simpa only [pow_one,Nat.cast_one] using p731_exp_shift x 1 j
  rw [p731_exp_shift x 2 j, he]
  norm_num

private def p731BracketLim (r : ℝ) (N : ℕ) : ℝ :=
  p731PrefixLim (N + 1) +
    (Real.log 3 - Real.log (3 * ((N : ℝ) + 1) + r)) / 3 -
    p731GammaDiff

private theorem p731_bracket_limit (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Tendsto (p731Bracket r N) (nhdsWithin 0 (Ioi 0))
      (nhds (p731BracketLim r N)) := by
  unfold p731Bracket p731BracketLim
  exact ((p731_prefix_limit (N + 1)).add
    (p731_log_scale_gap _ (by positivity))).sub tendsto_const_nhds

private theorem p731_prefixLim_gamma (N : ℕ) :
    p731PrefixLim (N + 1) =
      Real.BohrMollerup.logGammaSeq (1 / 3 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (2 / 3 : ℝ) N + Real.log (N : ℝ) / 3 := by
  have he : p731PrefixLim (N + 1) =
      ∑ j ∈ Finset.range (N + 1),
        (Real.log (2 / 3 + (j : ℝ)) - Real.log (1 / 3 + (j : ℝ))) := by
    unfold p731PrefixLim
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (2 : ℝ) + 3 * (j : ℝ) = 3 * (2 / 3 + (j : ℝ)) by ring,
      show (1 : ℝ) + 3 * (j : ℝ) = 3 * (1 / 3 + (j : ℝ)) by ring,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)]
    ring
  rw [he, Finset.sum_sub_distrib]
  unfold Real.BohrMollerup.logGammaSeq
  ring

private theorem p731_bracketLim_atTop (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (p731BracketLim r) atTop (nhds 0) := by
  have hA := Real.BohrMollerup.tendsto_log_gamma (by norm_num : (0 : ℝ) < 1 / 3)
  have hB := Real.BohrMollerup.tendsto_log_gamma (by norm_num : (0 : ℝ) < 2 / 3)
  have hg : Tendsto (fun N : ℕ =>
      Real.BohrMollerup.logGammaSeq (1 / 3 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (2 / 3 : ℝ) N - p731GammaDiff) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => p731GammaDiff) atTop (nhds p731GammaDiff) :=
      tendsto_const_nhds
    simpa only [p731GammaDiff,sub_self] using ((hA.sub hB).sub hc)
  have hlog : Tendsto (fun N : ℕ =>
      Real.log ((N : ℝ) + (1 + r / 3)) - Real.log (N : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_log_comp_add_sub_log (1 + r / 3)).comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ =>
      (Real.BohrMollerup.logGammaSeq (1 / 3 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (2 / 3 : ℝ) N - p731GammaDiff) -
          (Real.log ((N : ℝ) + (1 + r / 3)) - Real.log (N : ℝ)) / 3)
      atTop (nhds 0) := by
    simpa only [zero_div,sub_zero] using hg.sub (hlog.div_const 3)
  apply hz.congr'
  filter_upwards with N
  unfold p731BracketLim
  rw [p731_prefixLim_gamma,
    show 3 * ((N : ℝ) + 1) + r = 3 * ((N : ℝ) + (1 + r / 3)) by ring,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)]
  ring

/-- Constant term of the normalized logarithm, independently of the
continued-fraction evaluation and without a q-gamma limit. -/
theorem entry_7_3_1_oddG_tendsto_zero :
    Tendsto (ch07OddG 3 ch07Chi3) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hL := (Metric.tendsto_nhds.mp (p731_bracketLim_atTop 1 (by norm_num)))
    (ε / 2) hhalf
  have hU := (Metric.tendsto_nhds.mp (p731_bracketLim_atTop 0 (by norm_num)))
    (ε / 2) hhalf
  obtain ⟨N,hNl,hNu⟩ := (hL.and hU).exists
  have hxl := (Metric.tendsto_nhds.mp (p731_bracket_limit 1 (by norm_num) N))
    (ε / 2) hhalf
  have hxu := (Metric.tendsto_nhds.mp (p731_bracket_limit 0 (by norm_num) N))
    (ε / 2) hhalf
  have hNla : |p731BracketLim 1 N| < ε / 2 := by
    simpa only [Real.dist_eq,sub_zero] using hNl
  have hNua : |p731BracketLim 0 N| < ε / 2 := by
    simpa only [Real.dist_eq,sub_zero] using hNu
  filter_upwards [hxl,hxu,self_mem_nhdsWithin] with x hl hu hx
  have hx' : 0 < x := hx
  have hb := p731_bracket N x hx'
  have hla : |p731Bracket 1 N x - p731BracketLim 1 N| < ε / 2 := by
    simpa only [Real.dist_eq] using hl
  have hua : |p731Bracket 0 N x - p731BracketLim 0 N| < ε / 2 := by
    simpa only [Real.dist_eq] using hu
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · linarith only [(abs_lt.mp hNla).1,(abs_lt.mp hla).1,hb.1]
  · linarith only [(abs_lt.mp hNua).2,(abs_lt.mp hua).2,hb.2]

/-- The derivative of the Lambert kernel, in a form suitable for
exponentially decaying majorants on the positive half-line. -/
def entry731KernelSlope (t : ℝ) : ℝ :=
  -(Real.exp (-t) * (1 - Real.exp (-t) ^ 2)) /
    (1 + Real.exp (-t) + Real.exp (-t) ^ 2) ^ 2

theorem entry_7_3_1_kernel_hasDerivAt (t : ℝ) :
    HasDerivAt entry731Kernel (entry731KernelSlope t) t := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def, mul_neg] using
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
  have hd := (he.const_add (1 : ℝ)).add (he.pow 2)
  have hh := he.div hd (by positivity : 1 + Real.exp (-t) + Real.exp (-t) ^ 2 ≠ 0)
  have hval : (fun y : ℝ => Real.exp (-y) /
      (1 + Real.exp (-y) + Real.exp (-y) ^ 2)) = entry731Kernel :=
    funext (fun y => (p731_kernel_exp y).symm)
  rw [← hval]
  convert hh using 1 <;> try rfl
  unfold entry731KernelSlope
  change -(Real.exp (-t) * (1 - Real.exp (-t) ^ 2)) /
      (1 + Real.exp (-t) + Real.exp (-t) ^ 2) ^ 2 =
    (-Real.exp (-t) * (1 + Real.exp (-t) + Real.exp (-t) ^ 2) -
      Real.exp (-t) *
        (-Real.exp (-t) + ((2 : ℕ) : ℝ) * Real.exp (-t) ^ (2 - 1 : ℕ) *
          -Real.exp (-t))) /
      (1 + Real.exp (-t) + Real.exp (-t) ^ 2) ^ 2
  congr 1
  norm_num <;> ring

theorem entry_7_3_1_kernelSlope_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖entry731KernelSlope t‖ ≤ Real.exp (-t) := by
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
  have hn : 0 ≤ a * (1 - a ^ 2) := mul_nonneg ha.le (sub_nonneg.mpr ha2)
  have hd0 : 1 ≤ 1 + a + a^2 := by linarith [sq_nonneg a]
  have hd : 1 ≤ (1 + a + a^2)^2 := by
    nlinarith only [hd0,sq_nonneg (1 + a + a^2 - 1)]
  change ‖-(a * (1 - a ^ 2)) / (1 + a + a ^ 2) ^ 2‖ ≤ a
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hn,
    abs_of_nonneg (sq_nonneg (1 + a + a^2))]
  exact (div_le_self hn hd).trans
    (mul_le_of_le_one_right ha.le (by linarith [sq_nonneg a]))

private theorem p731_exp_index (x : ℝ) (m : ℕ) :
    Real.exp (-(((m : ℝ) + 1) * x)) = Real.exp (-x) ^ (m + 1) := by
  rw [← p731_exp_pow x (m + 1)]
  congr 1 <;> push_cast <;> ring

private theorem p731_log_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (ch07Product 3 ch07Chi3 y))
      (∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) x := by
  let u : ℕ → ℝ := fun m => Real.exp (-(x / 2)) ^ (m + 1)
  have hu : Summable u :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith)))
  have hd (m : ℕ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => entry731Kernel (((m : ℝ) + 1) * z) / ((m : ℝ) + 1))
        (entry731KernelSlope (((m : ℝ) + 1) * y)) y := by
    have hm : HasDerivAt (fun z : ℝ => ((m : ℝ) + 1) * z) ((m : ℝ) + 1) y := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul ((m : ℝ) + 1)
    have h := ((entry_7_3_1_kernel_hasDerivAt (((m : ℝ) + 1) * y)).comp y hm).div_const
      ((m : ℝ) + 1)
    convert h using 1 <;> try rfl
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity] <;> ring
  have hb (m : ℕ) (y : ℝ) (hy : y ∈ Ioi (x / 2)) :
      ‖entry731KernelSlope (((m : ℝ) + 1) * y)‖ ≤ u m := by
    have hy' : x / 2 < y := hy
    have hy0 : 0 < y := by linarith
    have hm : 0 < (m : ℝ) + 1 := by positivity
    calc
      _ ≤ Real.exp (-(((m : ℝ) + 1) * y)) :=
        entry_7_3_1_kernelSlope_bound _ (mul_nonneg hm.le hy0.le)
      _ ≤ Real.exp (-(((m : ℝ) + 1) * (x / 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hy'.le hm.le))
      _ = u m := p731_exp_index (x / 2) m
  have hx' : x ∈ Ioi (x / 2) := by change x / 2 < x; linarith
  have h : HasDerivAt
      (fun y : ℝ => ∑' m : ℕ, entry731Kernel (((m : ℝ) + 1) * y) / ((m : ℝ) + 1))
      (∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (x / 2)).isPreconnected
      (fun m y _ => hd m y) hb hx' (entry_7_3_1_log_lambert x hx).1 hx'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (entry_7_3_1_log_lambert y (show 0 < y from hy)).2

/-- Differentiation of the normalized logarithm on the open half-line. -/
theorem entry_7_3_1_oddG_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (ch07OddG 3 ch07Chi3)
      ((∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) + 1 / (3 * x)) x := by
  have hm : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (3 : ℝ)
  have hh := ((Real.hasDerivAt_log (show (3 : ℝ) * x ≠ 0 by positivity)).comp x hm).div_const
    (3 : ℝ)
  have hn : HasDerivAt (fun y : ℝ => Real.log (3 * y) / 3) (1 / (3 * x)) x := by
    convert hh using 1 <;> try rfl
    field_simp [hx.ne'] <;> ring
  have h := ((p731_log_hasDerivAt x hx).add hn).sub_const p731GammaDiff
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => p731_oddG_eq y)

end

-- Arbitrary-index arithmetic, specialized to the character modulo three.
noncomputable section
open Set MeasureTheory

private lemma p731_sin_block (m r : ℕ) (hr : r < 3) :
    (2 / Real.sqrt 3) * Real.sin (2 * Real.pi * ((3 * m + r : ℕ) : ℝ) * (1 / 3)) =
      ch07Chi3 r := by
  rw [show 2 * Real.pi * ((3 * m + r : ℕ) : ℝ) * (1 / 3) =
      2 * Real.pi * (r : ℝ) * (1 / 3) + (m : ℝ) * (2 * Real.pi) by
    push_cast
    ring, Real.sin_add_nat_mul_two_pi]
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  interval_cases r
  · norm_num [ch07Chi3]
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 3) = Real.pi - Real.pi / 3 by
      norm_num <;> ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ch07Chi3] <;> field_simp [hs] <;> ring
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) * (1 / 3) =
        2 * Real.pi - (Real.pi - Real.pi / 3) by norm_num <;> ring,
      Real.sin_two_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ch07Chi3] <;> field_simp [hs] <;> ring

private lemma p731_zeta_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07Zeta (2 * k) =
      (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 /
        ((2 * k).factorial : ℝ) * (bernoulli (2 * k) : ℝ) := by
  have h := hasSum_one_div_nat_pow_mul_cos hk (x := (0 : ℝ))
    (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  change HasSum
    (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k) *
      Real.cos (2 * Real.pi * (n : ℝ) * 0))
    ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 /
      ((2 * k).factorial : ℝ) * bernoulliFun (2 * k) 0) at h
  rw [bernoulliFun_eval_zero] at h
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have h0 : (1 : ℝ) / (0 : ℝ) ^ (2 * k) = 0 := by
    rw [zero_pow (by omega : 2 * k ≠ 0), div_zero]
  have he : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) = ch07Zeta (2 * k) := by
    rw [h.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, h0, zero_add, ch07Zeta]
  exact he.symm.trans h.tsum_eq

private lemma p731_L_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07L 3 ch07Chi3 (2 * k + 1) =
      (2 / Real.sqrt 3) *
        ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 /
          ((2 * k + 1).factorial : ℝ) *
            bernoulliFun (2 * k + 1) (1 / 3)) := by
  let f : ℕ → ℝ := fun n =>
    1 / (n : ℝ) ^ (2 * k + 1) *
      ((2 / Real.sqrt 3) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3)))
  have hf : HasSum f
      ((2 / Real.sqrt 3) *
        ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 /
          ((2 * k + 1).factorial : ℝ) *
            bernoulliFun (2 * k + 1) (1 / 3))) := by
    have h := (hasSum_one_div_nat_pow_mul_sin hk (x := (1 / 3 : ℝ))
      (by norm_num)).mul_left (2 / Real.sqrt 3)
    refine h.congr_fun ?_
    intro n
    dsimp only [f]
    ring
  let e : ℕ × Fin 3 ≃ ℕ := (Nat.divModEquiv 3).symm
  have he : Summable (fun p : ℕ × Fin 3 => f (e p)) :=
    hf.summable.comp_injective e.injective
  have hblock (m : ℕ) :
      ch07LTerm 3 ch07Chi3 (2 * k + 1) m =
        ∑' r : Fin 3, f (e (m, r)) := by
    calc
      _ = ∑ r ∈ Finset.range 3, f (3 * m + r) := by
        unfold ch07LTerm
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hz : 3 * m + r = 0
        · simp [f, hz]
        · simp only [f, if_neg hz, p731_sin_block m r (Finset.mem_range.mp hr)]
          ring
      _ = _ := by
        rw [tsum_fintype]
        change (∑ r ∈ Finset.range 3, f (3 * m + r)) =
          ∑ r : Fin 3, f (m * 3 + (r : ℕ))
        rw [Nat.mul_comm m 3]
        exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => f (3 * m + r)) 3).symm
  unfold ch07L
  calc
    _ = ∑' m : ℕ, ∑' r : Fin 3, f (e (m, r)) := tsum_congr hblock
    _ = ∑' p : ℕ × Fin 3, f (e p) := he.tsum_prod.symm
    _ = ∑' n : ℕ, f n := e.tsum_eq f
    _ = _ := hf.tsum_eq

theorem entry_7_3_1_coefficient_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07Coefficient 3 ch07Chi3 (2 * k) =
      2 * (3 : ℝ) ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) * bernoulliFun (2 * k + 1) (1 / 3) /
        (((2 * k : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
  unfold ch07Coefficient
  norm_num only [Nat.cast_ofNat]
  rw [p731_zeta_bernoulli k hk, p731_L_bernoulli k hk]
  let d : ℕ := 2 * k
  let s : ℝ := (-1 : ℝ) ^ (k + 1)
  let B : ℝ := bernoulli d
  let C : ℝ := bernoulliFun (d + 1) (1 / 3)
  let a : ℝ := Real.sqrt 3
  let b : ℝ := 2 * Real.pi
  change 4 * Real.Gamma (d : ℝ) *
      (s * b ^ d / 2 / (d.factorial : ℝ) * B) *
      ((2 / a) * (s * b ^ (d + 1) / 2 / ((d + 1).factorial : ℝ) * C)) /
      (b / a) ^ (2 * d + 1) =
    2 * (3 : ℝ) ^ d * B * C /
      ((d : ℝ) * ((d + 1).factorial : ℝ))
  have hd : 0 < d := by dsimp only [d]; omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let j : ℕ := d - 1
  have hj : j + 1 = d := by dsimp only [j]; omega
  have hG : Real.Gamma (d : ℝ) = (j.factorial : ℝ) := by
    rw [← hj, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hfac : (d.factorial : ℝ) = (d : ℝ) * Real.Gamma (d : ℝ) := by
    rw [hG, ← hj, Nat.factorial_succ, Nat.cast_mul]
  have hD : (d.factorial : ℝ) ≠ 0 := by positivity
  have hE : ((d + 1).factorial : ℝ) ≠ 0 := by positivity
  have hG0 : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hdR).ne'
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha2 : a^2 = 3 := Real.sq_sqrt (by norm_num)
  have hap : a ^ (2*d+1) = (3:ℝ)^d * a := by
    rw [pow_succ, pow_mul, ha2]
  have hsg : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega, pow_mul]
    norm_num
  have hp : b ^ d * b ^ (d + 1) = b ^ (2 * d + 1) := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
  rw [div_pow, hap]
  calc
    _ = (Real.Gamma (d : ℝ) * (s * s) * (b ^ d * b ^ (d + 1)) *
        2 * (3 : ℝ)^d * B * C) /
        ((d.factorial : ℝ) * ((d + 1).factorial : ℝ) * b ^ (2*d+1)) := by
      field_simp [hD,hE,ha.ne',hb.ne'] <;> ring
    _ = _ := by
      rw [hsg,hp,hfac]
      field_simp [hdR.ne',hE,hG0,hb.ne'] <;> ring

-- A single cell of Euler--Maclaurin, with no periodic-extension
-- regularity problem at integer boundaries.
private lemma p731_cell_parts (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (k : ℕ) (a h : ℝ) :
    h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (k + 1) t * g (a + h * t)) =
      bernoulliFun (k + 1) 1 * f (a + h) -
      bernoulliFun (k + 1) 0 * f a -
      ((k + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f (a + h * t)) := by
  have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (a + h * u))
      (g (a + h * t) * h) t := (hf (a + h * t)).comp t (ha t)
  have hb (t : ℝ) : HasDerivAt (bernoulliFun (k + 1))
      (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) t := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_bernoulliFun (k + 1) t
  have hgc : Continuous (fun t : ℝ => g (a + h * t) * h) :=
    (hg.comp (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul continuous_const
  have hbc : Continuous (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * bernoulliFun k t) :=
    continuous_const.mul (continuous_bernoulliFun k)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t _ => hb t) (fun t _ => hd t)
    (hbc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
  change (∫ t : ℝ in (0 : ℝ)..1,
      bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
    bernoulliFun (k + 1) 1 * f (a + h * 1) -
    bernoulliFun (k + 1) 0 * f (a + h * 0) -
    (∫ t : ℝ in (0 : ℝ)..1,
      (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) * f (a + h * t)) at hi
  have hleft :
      (∫ t : ℝ in (0 : ℝ)..1,
        bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
      h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (k + 1) t * g (a + h * t)) := by
    rw [show (fun t : ℝ => bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
        (fun t : ℝ => (bernoulliFun (k + 1) t * g (a + h * t)) * h) by
      funext t; ring, intervalIntegral.integral_mul_const, mul_comm]
  have hright :
      (∫ t : ℝ in (0 : ℝ)..1,
        (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) * f (a + h * t)) =
      ((k + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f (a + h * t)) := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hleft, hright, mul_one, mul_zero, add_zero] at hi
  exact hi

private def p731CellMoment (f : ℝ → ℝ) (k : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M,
    (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f ((m : ℝ) * h + h * t))

/-- All higher Bernoulli boundary terms telescope over adjacent cells. -/
private lemma p731_moment_parts (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (k : ℕ) (hk : k ≠ 0) (h : ℝ) (M : ℕ) :
    h * p731CellMoment g (k + 1) h M =
      bernoulliFun (k + 1) 0 * (f ((M : ℝ) * h) - f 0) -
        ((k + 1 : ℕ) : ℝ) * p731CellMoment f k h M := by
  induction M with
  | zero => simp [p731CellMoment]
  | succ M ih =>
    have hc := p731_cell_parts f g hf hg k ((M : ℝ) * h) h
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : k + 1 ≠ 1),
      show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [Nat.cast_add, Nat.cast_one] at hc
    simp only [p731CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

/-- The first cell identity expresses a right-endpoint sum in terms of
the zeroth and first Bernoulli moments. -/
private lemma p731_right_sum (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, f (((m : ℝ) + 1) * h)) =
      p731CellMoment f 0 h M + h * p731CellMoment g 1 h M +
        (f ((M : ℝ) * h) - f 0) / 2 := by
  induction M with
  | zero => simp [p731CellMoment]
  | succ M ih =>
    have hc := p731_cell_parts f g hf hg 0 ((M : ℝ) * h) h
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    have hB1 : bernoulliFun 1 1 = (1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    have hB0 : bernoulliFun 1 0 = -(1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, hB1, hB0] at hc
    simp only [p731CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih - hc

-- Recover the asymptotic of a function from a derivative remainder,
-- using its independently established right-hand constant term.
private lemma p731_integrate_littleO (f g : ℝ → ℝ) (k : ℕ)
    (hf : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hg : g =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ k)) :
    f =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (k + 1)) := by
  rw [isLittleO_iff] at hg ⊢
  intro ε hε
  have hm : {t : ℝ | ‖g t‖ ≤ ε * ‖t ^ k‖} ∈ nhdsWithin 0 (Ioi 0) := hg hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  have hI : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hI] with x hx
  have hx0 : 0 < x := hx.1
  have hyset : Ioo (0 : ℝ) x ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x, hx0, Subset.rfl⟩
  have hnorm : ∀ᶠ y in nhdsWithin 0 (Ioi 0),
      ‖f x - f y‖ ≤ ε * x ^ (k + 1) := by
    filter_upwards [hyset] with y hy
    have hder (t : ℝ) (ht : t ∈ Icc y x) : DifferentiableAt ℝ f t :=
      (hd t (hy.1.trans_le ht.1)).differentiableAt
    have hb (t : ℝ) (ht : t ∈ Icc y x) : ‖deriv f t‖ ≤ ε * x ^ k := by
      have ht0 : 0 < t := hy.1.trans_le ht.1
      have htδ : t ∈ Ioo (0 : ℝ) δ := ⟨ht0, ht.2.trans_lt hx.2⟩
      have htbound : ‖g t‖ ≤ ε * ‖t ^ k‖ := hsub htδ
      rw [Real.norm_eq_abs (t ^ k), abs_of_nonneg (pow_nonneg ht0.le _)] at htbound
      rw [(hd t ht0).deriv]
      exact htbound.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 k) hε.le)
    have h := (convex_Icc y x).norm_image_sub_le_of_norm_deriv_le hder hb
      (show y ∈ Icc y x from ⟨le_rfl, hy.2.le⟩)
      (show x ∈ Icc y x from ⟨hy.2.le, le_rfl⟩)
    calc
      ‖f x - f y‖ ≤ (ε * x ^ k) * ‖x - y‖ := h
      _ = (ε * x ^ k) * (x - y) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2.le)]
      _ ≤ (ε * x ^ k) * x := mul_le_mul_of_nonneg_left
        (by linarith [hy.1]) (mul_nonneg hε.le (pow_nonneg hx0.le _))
      _ = ε * x ^ (k + 1) := by rw [pow_succ]; ring
  have hc : Tendsto (fun _ : ℝ => f x) (nhdsWithin 0 (Ioi 0)) (nhds (f x)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun y : ℝ => ‖f x - f y‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ‖f x‖) := by
    simpa only [sub_zero] using (hc.sub hf).norm
  have hle := le_of_tendsto hlim hnorm
  rw [Real.norm_eq_abs (x ^ (k + 1)), abs_of_nonneg (pow_nonneg hx0.le _)]
  exact hle

/-- The remaining derivative expansion is sufficient for the exact
second conjunct, with no additional normalization constant. -/
theorem entry_7_3_1_expansion_of_derivative (N : ℕ) (hN : 1 ≤ N)
    (hD : (fun x : ℝ =>
        ((∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) + 1 / (3 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 3 ch07Chi3 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1))) :
    (fun x : ℝ => ch07OddG 3 ch07Chi3 x -
      ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 3 ch07Chi3 (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  let P : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 3 ch07Chi3 (2 * n) * x ^ (2 * n)
  let D : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N,
      ch07Coefficient 3 ch07Chi3 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1)
  have hP0 : P 0 = 0 := by
    unfold P
    apply Finset.sum_eq_zero
    intro n hn
    have hn' : 2 * n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [zero_pow hn', mul_zero]
  have hPc : Continuous P := by dsimp only [P]; fun_prop
  have hPt : Tendsto P (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ht : Tendsto P (nhds (0 : ℝ)) (nhds (P 0)) :=
      hPc.continuousAt.tendsto
    simpa only [hP0] using ht.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hPd (x : ℝ) : HasDerivAt P (D x) x := by
    unfold P D
    apply HasDerivAt.fun_sum
    intro n hn
    simpa only [mul_assoc] using
      (hasDerivAt_pow (2 * n) x).const_mul (ch07Coefficient 3 ch07Chi3 (2 * n))
  have h0 : Tendsto (fun x => ch07OddG 3 ch07Chi3 x - P x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [sub_zero] using entry_7_3_1_oddG_tendsto_zero.sub hPt
  have h := p731_integrate_littleO _ _ (2 * N - 1) h0
    (fun x hx => (entry_7_3_1_oddG_hasDerivAt x hx).sub (hPd x)) hD
  simpa only [P, show 2 * N - 1 + 1 = 2 * N by omega] using h

end


-- Arbitrary kernel derivatives, with a uniform exponentially decreasing bound.
noncomputable section
open Set MeasureTheory

private abbrev p731J (j : ℕ) : ℝ → ℝ :=
  iteratedDeriv j entry731Kernel

private lemma p731_Ksmooth : ContDiff ℝ ⊤ entry731Kernel := by
  have he : ContDiff ℝ ⊤ (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have hd : ContDiff ℝ ⊤ (fun t : ℝ => 1 + Real.exp (-t) + Real.exp (-t)^2) :=
    (contDiff_const.add he).add (he.pow 2)
  rw [show entry731Kernel = (fun t => Real.exp (-t) /
    (1 + Real.exp (-t) + Real.exp (-t)^2)) from funext p731_kernel_exp]
  exact he.div hd (fun t => by positivity)

private lemma p731_Jcontinuous (j : ℕ) : Continuous (p731J j) :=
  ContDiff.continuous_iteratedDeriv' j (p731_Ksmooth.of_le le_top)

private lemma p731_Jderiv (j : ℕ) (t : ℝ) :
    HasDerivAt (p731J j) (p731J (j + 1) t) t := by
  change HasDerivAt (iteratedDeriv j entry731Kernel)
    (iteratedDeriv (j + 1) entry731Kernel t) t
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv' j
    (p731_Ksmooth.of_le le_top)) t).hasDerivAt

private lemma p731_Jzero : p731J 0 = entry731Kernel := iteratedDeriv_zero

private lemma p731_Jone : p731J 1 = entry731KernelSlope := by
  change iteratedDeriv (0 + 1) entry731Kernel = entry731KernelSlope
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  funext t
  exact (entry_7_3_1_kernel_hasDerivAt t).deriv

private lemma p731_Kzero : p731J 0 0 = 1 / 3 := by
  rw [p731_Jzero]
  rw [p731_kernel_exp]; norm_num

private lemma p731_Konezero : p731J 1 0 = 0 := by
  rw [p731_Jone]
  norm_num [entry731KernelSlope]


-- A fixed rational denominator and polynomial numerators for every jet.
private def p731DenPoly : Polynomial ℝ := 1 + Polynomial.X + Polynomial.X^2

private lemma p731_den_eval (z : ℝ) :
    p731DenPoly.eval z = 1+z+z^2 := by simp [p731DenPoly]

private def p731JetPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => -((p731JetPoly n + Polynomial.X * (p731JetPoly n).derivative) * p731DenPoly) +
      Polynomial.C ((n+1:ℕ):ℝ) * Polynomial.X * p731JetPoly n * p731DenPoly.derivative

private lemma p731_Jpoly (n : ℕ) :
    p731J n = fun t => Real.exp (-t) * (p731JetPoly n).eval (Real.exp (-t)) /
      (p731DenPoly.eval (Real.exp (-t)))^(n+1) := by
  induction n with
  | zero =>
    funext t
    rw [p731_Jzero,p731_kernel_exp,p731_den_eval]
    simp [p731JetPoly]
  | succ n ih =>
    change iteratedDeriv (n+1) entry731Kernel = _
    rw [iteratedDeriv_succ, show iteratedDeriv n entry731Kernel = _ from ih]
    funext t
    let a := Real.exp (-t)
    let P := p731JetPoly n
    let D := p731DenPoly
    have hD : 0 < D.eval a := by dsimp only [D]; rw [p731_den_eval]; positivity
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-a) t := by
      simpa [a,Function.comp_def,mul_neg] using
        (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hp := (P.hasDerivAt a).comp t he
    have hd := (D.hasDerivAt a).comp t he
    have hh := (he.mul hp).div (hd.pow (n+1))
      (pow_ne_zero _ hD.ne')
    have hh' : deriv (fun y : ℝ => Real.exp (-y) * P.eval (Real.exp (-y)) /
        (D.eval (Real.exp (-y)))^(n+1)) t =
        (((-a)*P.eval a + a*(P.derivative.eval a*(-a)))*D.eval a^(n+1) -
          a*P.eval a*(((n+1:ℕ):ℝ)*D.eval a^n*(D.derivative.eval a*(-a)))) /
          (D.eval a^(n+1))^2 := by
      convert hh.deriv using 1 <;> rfl
    change deriv (fun y : ℝ => Real.exp (-y) * P.eval (Real.exp (-y)) /
      (D.eval (Real.exp (-y)))^(n+1)) t = _
    rw [hh']
    change _ = a * (p731JetPoly (n+1)).eval a / (D.eval a)^(n+2)
    simp only [p731JetPoly,Polynomial.eval_neg,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
    change _ = a * (-((P.eval a + a*P.derivative.eval a)*D.eval a) +
      ((n+1:ℕ):ℝ)*a*P.eval a*D.derivative.eval a) / (D.eval a)^(n+2)
    rw [show n+2=(n+1)+1 by omega,pow_succ (D.eval a) (n+1),pow_succ (D.eval a) n]
    field_simp [hD.ne',pow_ne_zero n hD.ne'] <;> ring

private lemma p731_Jbound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖p731J n t‖ ≤ C * Real.exp (-t) := by
  have hp : Continuous (fun y : ℝ => (p731JetPoly n).eval y) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro t ht
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hd : 1 ≤ p731DenPoly.eval a := by rw [p731_den_eval]; nlinarith [ha.le,sq_nonneg a]
  have hd' : 1 ≤ (p731DenPoly.eval a)^(n+1) := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hd (n+1))
  have hp' : ‖(p731JetPoly n).eval a‖ ≤ max B 0 :=
    (hB a ⟨ha.le,ha1⟩).trans (le_max_left _ _)
  rw [p731_Jpoly]
  change ‖a*(p731JetPoly n).eval a/(p731DenPoly.eval a)^(n+1)‖ ≤ max B 0*a
  rw [norm_div,norm_mul,Real.norm_eq_abs a,abs_of_pos ha,
    Real.norm_eq_abs ((p731DenPoly.eval a)^(n+1)),abs_of_nonneg (zero_le_one.trans hd')]
  calc
    _ ≤ a * ‖(p731JetPoly n).eval a‖ := div_le_self (by positivity) hd'
    _ ≤ a * max B 0 := mul_le_mul_of_nonneg_left hp' ha.le
    _ = _ := mul_comm _ _

private lemma p731_Jend (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (fun M : ℕ => p731J n ((M : ℝ) * h)) atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := p731_Jbound n
  have hq := Real.exp_pos (-h)
  have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht : Tendsto (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul C
    have heq : (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) =
        (fun M : ℕ => C * (Real.exp (-h)) ^ M) := by
      funext M
      rw [show -((M : ℝ) * h) = -(M : ℝ) * h by ring,
        p731_exp_pow h M]
    rw [heq]
    simpa only [mul_zero] using hpow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun M => norm_nonneg _) (fun M => hb _ (by positivity)) ht

-- The Bernoulli-polynomial recurrence is a finite, purely algebraic identity.
private lemma p731_Bsum (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x) =
      ((n + 1 : ℕ) : ℝ) * x ^ n := by
  have hB (j : ℕ) : Polynomial.aeval x (Polynomial.bernoulli j) = bernoulliFun j x := by
    rw [bernoulliFun, Polynomial.eval_map_algebraMap]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        Polynomial.aeval x (((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.aeval_mul,
        Polynomial.aeval_C, hB j] <;> simp only [map_natCast]
    _ = Polynomial.aeval x (∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      rw [map_sum]
    _ = _ := by
      rw [Polynomial.sum_bernoulli, Polynomial.aeval_monomial] <;>
        simp only [map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]


private def p731A (n : ℕ) : ℝ :=
  (bernoulliFun (n + 1) (2 / 3) - bernoulliFun (n + 1) (1 / 3)) /
    ((n + 1 : ℕ) : ℝ)

private lemma p731_Arec (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * p731A j) =
      (2 / 3 : ℝ) ^ (n + 1) - (1 / 3 : ℝ) ^ (n + 1) := by
  have hs : (∑ j ∈ Finset.range (n + 2), ((n + 2).choose j : ℝ) *
        (bernoulliFun j (2 / 3) - bernoulliFun j (1 / 3))) =
      ((n + 2 : ℕ) : ℝ) * ((2 / 3 : ℝ) ^ (n + 1) - (1 / 3 : ℝ) ^ (n + 1)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [p731_Bsum (n + 1) (2 / 3), p731_Bsum (n + 1) (1 / 3)]
  rw [Finset.sum_range_succ'] at hs
  simp only [bernoulliFun_zero, sub_self, mul_zero, add_zero] at hs
  apply mul_left_cancel₀ (show ((n + 2 : ℕ) : ℝ) ≠ 0 by positivity)
  rw [Finset.mul_sum, ← hs]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : ((n + 2 : ℕ) : ℝ) * ((n + 1).choose j : ℝ) =
      ((n + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) j
  unfold p731A
  rw [← mul_assoc, hc]
  field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity] <;> ring

private def p731H (t : ℝ) : ℝ := entry731Kernel ((1 / 3 : ℝ) * t)

private lemma p731_Hsmooth (n : ℕ) : ContDiff ℝ n p731H := by
  unfold p731H
  exact (p731_Ksmooth.of_le le_top).comp
    (by fun_prop : ContDiff ℝ n (fun t : ℝ => (1 / 3 : ℝ) * t))

private lemma p731_Hidentity :
    (fun t : ℝ => p731H t * (Real.exp (1 * t) - 1)) =
      (fun t : ℝ => Real.exp ((2 / 3 : ℝ) * t) - Real.exp ((1 / 3 : ℝ) * t)) := by
  funext t
  let a := Real.exp ((1 / 3 : ℝ) * t)
  have ha : 0 < a := Real.exp_pos _
  have h3 : Real.exp (1 * t) = a ^ 3 := by
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have h2 : Real.exp ((2 / 3 : ℝ) * t) = a ^ 2 := by
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have hH : p731H t = a / (1 + a + a ^ 2) := by
    unfold p731H
    rw [p731_kernel_exp, Real.exp_neg]
    change a⁻¹ / (1 + a⁻¹ + a⁻¹ ^ 2) = _
    field_simp [ha.ne',show 1 + a + a^2 ≠ 0 by positivity,
      show 1 + a⁻¹ + a⁻¹ ^ 2 ≠ 0 by positivity] <;> ring
  rw [hH,h3,h2]
  change a / (1 + a + a^2) * (a^3 - 1) = a^2 - a
  field_simp [show 1 + a + a^2 ≠ 0 by positivity] <;> ring

private lemma p731_exp_smooth (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => Real.exp (c * t)) := by fun_prop

private lemma p731_exp_iteratedDeriv (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (c * t)) =
      fun t => c ^ n * Real.exp (c * t) := by
  induction n with
  | zero =>
      funext t
      simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have he : HasDerivAt (fun y : ℝ => Real.exp (c * y))
          (Real.exp (c * t) * c) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      calc
        deriv (fun y : ℝ => c ^ n * Real.exp (c * y)) t =
            c ^ n * (Real.exp (c * t) * c) := (he.const_mul (c ^ n)).deriv
        _ = c ^ (n + 1) * Real.exp (c * t) := by rw [pow_succ]; ring

private lemma p731_Hrec (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j p731H 0) =
      (2 / 3 : ℝ) ^ (n + 1) - (1 / 3 : ℝ) ^ (n + 1) := by
  let E : ℝ → ℝ := fun t => Real.exp (1 * t) - 1
  have hE (j : ℕ) : ContDiff ℝ j E :=
    (p731_exp_smooth 1 j).sub contDiff_const
  have hdE (j : ℕ) : iteratedDeriv j E 0 = if j = 0 then 0 else 1 := by
    have hc : ContDiff ℝ j (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    unfold E
    rw [iteratedDeriv_fun_sub (p731_exp_smooth 1 j).contDiffAt hc.contDiffAt,
      p731_exp_iteratedDeriv 1 j, iteratedDeriv_const]
    by_cases hj : j = 0 <;> simp [hj]
  have hh := congrArg (fun f : ℝ → ℝ => iteratedDeriv (n + 1) f 0) p731_Hidentity
  change iteratedDeriv (n + 1) (fun t => p731H t * E t) 0 =
    iteratedDeriv (n + 1)
      (fun t : ℝ => Real.exp ((2 / 3 : ℝ) * t) - Real.exp ((1 / 3 : ℝ) * t)) 0 at hh
  rw [iteratedDeriv_fun_mul (p731_Hsmooth (n + 1)).contDiffAt (hE (n + 1)).contDiffAt,
    iteratedDeriv_fun_sub (p731_exp_smooth (2 / 3) (n + 1)).contDiffAt
      (p731_exp_smooth (1 / 3) (n + 1)).contDiffAt,
    p731_exp_iteratedDeriv (2 / 3) (n + 1),
    p731_exp_iteratedDeriv (1 / 3) (n + 1)] at hh
  simp only [mul_zero, Real.exp_zero, mul_one] at hh
  rw [Finset.sum_range_succ] at hh
  have hz : iteratedDeriv (n + 1 - (n + 1)) E 0 = 0 := by
    rw [Nat.sub_self]
    simpa using hdE 0
  rw [hz, mul_zero, add_zero] at hh
  simp only [hdE] at hh
  calc
    _ = ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j p731H 0 *
        (if n + 1 - j = 0 then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega : n + 1 - j ≠ 0), mul_one]
    _ = _ := hh

private lemma p731_Hjet (n : ℕ) : iteratedDeriv n p731H 0 = p731A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := p731_Hrec n
    have h2 := p731_Arec n
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h1 h2
    have he : (∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * iteratedDeriv j p731H 0) =
        ∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * p731A j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [he] at h1
    apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    linarith only [h1, h2]

private lemma p731_Jvalue (n : ℕ) : p731J n 0 = (3 : ℝ) ^ n * p731A n := by
  have he : entry731Kernel = fun t => p731H (3 * t) := by
    funext t
    unfold p731H
    congr 1
    ring
  change iteratedDeriv n entry731Kernel 0 = _
  rw [he, iteratedDeriv_comp_const_mul (p731_Hsmooth n) 3]
  simp only [mul_zero, p731_Hjet]

private lemma p731_Jcoefficient (n : ℕ) (hn : n ≠ 0) :
    -bernoulliFun (2 * n) 0 / ((2 * n).factorial : ℝ) * p731J (2 * n) 0 =
      ch07Coefficient 3 ch07Chi3 (2 * n) * ((2 * n : ℕ) : ℝ) := by
  let d : ℕ := 2 * n
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by dsimp [d]; omega)
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  have hs : (-1 : ℝ) ^ (d + 1) = -1 := by
    dsimp only [d]
    rw [pow_succ, pow_mul]
    norm_num
  have hB := bernoulliFun_eval_one_sub (k := d + 1) (x := (1 / 3 : ℝ))
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hs, neg_one_mul] at hB
  rw [entry_7_3_1_coefficient_bernoulli n hn, p731_Jvalue, bernoulliFun_eval_zero]
  change -(bernoulli d : ℝ) / (d.factorial : ℝ) * ((3 : ℝ) ^ d * p731A d) =
    (2 * (3 : ℝ)^d * (bernoulli d : ℝ) * bernoulliFun (d + 1) (1 / 3) /
      ((d : ℝ) * ((d + 1).factorial : ℝ))) * (d : ℝ)
  unfold p731A
  rw [hB, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hd,hd1,hf] <;> ring

private lemma p731_Jmoment_zero (h : ℝ) (M : ℕ) :
    h * p731CellMoment (p731J 1) 0 h M = p731J 0 ((M : ℝ) * h) - p731J 0 0 := by
  induction M with
  | zero => simp [p731CellMoment]
  | succ M ih =>
    let a := (M : ℝ) * h
    have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => p731J 0 (a + h * u))
        (p731J 1 (a + h * t) * h) t := by
      simpa only [Function.comp_def] using
        (p731_Jderiv 0 (a + h * t)).comp t (ha t)
    have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _ => hd t)
      (show IntervalIntegrable (fun t : ℝ => p731J 1 (a + h * t) * h) volume 0 1 from
        (((p731_Jcontinuous 1).comp (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul
          continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, mul_one, mul_zero, add_zero] at hc
    dsimp only [a] at hc
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [p731CellMoment, bernoulliFun_zero, one_mul, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

private def p731Rem (k : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ k / (k.factorial : ℝ) * p731CellMoment (p731J (k + 1)) k h M

private def p731Boundary (n : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0 *
    (p731J (2 * n + 2) ((M : ℝ) * h) - p731J (2 * n + 2) 0)

private lemma p731_rem_step (k : ℕ) (hk : k ≠ 0) (h : ℝ) (M : ℕ) :
    p731Rem k h M + p731Rem (k + 1) h M =
      h ^ k / ((k + 1).factorial : ℝ) * bernoulliFun (k + 1) 0 *
        (p731J (k + 1) ((M : ℝ) * h) - p731J (k + 1) 0) := by
  have hc := p731_moment_parts (p731J (k + 1)) (p731J (k + 1 + 1))
    (p731_Jderiv (k + 1)) (p731_Jcontinuous (k + 1 + 1)) k hk h M
  have he : h ^ k / (k.factorial : ℝ) =
      h ^ k / ((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity,
      show (k.factorial : ℝ) ≠ 0 by positivity] <;> ring
  have he' : h ^ (k + 1) / ((k + 1).factorial : ℝ) =
      h ^ k / ((k + 1).factorial : ℝ) * h := by rw [pow_succ]; ring
  unfold p731Rem
  rw [he, he']
  linear_combination (h ^ k / ((k + 1).factorial : ℝ)) * hc

private lemma p731_rem_pair (n : ℕ) (h : ℝ) (M : ℕ) :
    p731Rem (2 * n + 1) h M = p731Boundary n h M + p731Rem (2 * n + 3) h M := by
  have h1 := p731_rem_step (2 * n + 1) (by omega) h M
  have h2 := p731_rem_step (2 * n + 2) (by omega) h M
  have hz : bernoulliFun (2 * n + 3) 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd (show Odd (2 * n + 3) from
      ⟨n + 1, by omega⟩) (by omega)]
    norm_num
  simp only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
  simp only [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hz, mul_zero, zero_mul] at h2
  unfold p731Boundary
  linarith only [h1, h2]

private lemma p731_finite_em (N : ℕ) (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, p731J 1 (((m : ℝ) + 1) * h)) =
      p731CellMoment (p731J 1) 0 h M +
      (p731J 1 ((M : ℝ) * h) - p731J 1 0) / 2 +
      (∑ n ∈ Finset.range N, p731Boundary n h M) +
      p731Rem (2 * N + 1) h M := by
  induction N with
  | zero =>
    have hc := p731_right_sum (p731J 1) (p731J 2) (p731_Jderiv 1) (p731_Jcontinuous 2) h M
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_zero, add_zero, p731Rem,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one] 
    linarith only [hc]
  | succ N ih =>
    rw [Finset.sum_range_succ, show 2 * (N + 1) + 1 = 2 * N + 3 by omega]
    linarith only [ih, p731_rem_pair N h M]

-- The important uniform estimate: multiplying a cell moment by h removes
-- the apparent 1/h loss from summing an exponentially decaying majorant.
private lemma p731_moment_bound (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, h * ‖p731CellMoment (p731J j) k h M‖ ≤ C := by
  obtain ⟨A, hA, hAb⟩ := p731_Jbound j
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  refine ⟨2 * (B' * A), by positivity, ?_⟩
  intro h hh hg M
  let q := Real.exp (-h)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hcell (m : ℕ) :
      ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * p731J j ((m : ℝ) * h + h * t)‖ ≤
        B' * A * q ^ m := by
    have hb (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖bernoulliFun k t * p731J j ((m : ℝ) * h + h * t)‖ ≤ B' * A * q ^ m := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hb1 : ‖bernoulliFun k t‖ ≤ B' :=
        (hB t ⟨ht0, ht.2⟩).trans (le_max_left _ _)
      have hb2 := hAb ((m : ℝ) * h + h * t) (by positivity)
      have hex : Real.exp (-((m : ℝ) * h + h * t)) ≤ q ^ m := by
        dsimp only [q]
        rw [← p731_exp_pow]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hh.le ht0]
      rw [norm_mul]
      calc
        _ ≤ B' * (A * Real.exp (-((m : ℝ) * h + h * t))) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) hB'
        _ ≤ B' * (A * q ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hex hA) hB'
        _ = _ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [sub_zero, abs_one, mul_one] using hI
  have hM : ‖p731CellMoment (p731J j) k h M‖ ≤
      (B' * A) * (∑ m ∈ Finset.range M, q ^ m) := by
    unfold p731CellMoment
    calc
      _ ≤ ∑ m ∈ Finset.range M,
          ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * p731J j ((m : ℝ) * h + h * t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range M, B' * A * q ^ m :=
        Finset.sum_le_sum (fun m _ => hcell m)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hs := (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (Finset.range M)
    (fun m _ => pow_nonneg hq.le m)
  rw [tsum_geometric_of_lt_one hq.le hq1] at hs
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hhq : h / (1 - q) ≤ 2 := (div_le_iff₀ hp).2 hg
  have hsum : h * (∑ m ∈ Finset.range M, q ^ m) ≤ 2 := by
    calc
      _ ≤ h * ((1 - q)⁻¹) := mul_le_mul_of_nonneg_left hs hh.le
      _ = h / (1 - q) := by ring
      _ ≤ _ := hhq
  calc
    _ ≤ h * ((B' * A) * (∑ m ∈ Finset.range M, q ^ m)) :=
      mul_le_mul_of_nonneg_left hM hh.le
    _ = (B' * A) * (h * (∑ m ∈ Finset.range M, q ^ m)) := by ring
    _ ≤ (B' * A) * 2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hB' hA)
    _ = _ := by ring

private lemma p731_rem_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, ‖p731Rem (2 * N + 1) h M‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨A, hA, hb⟩ := p731_moment_bound (2 * N + 1 + 1) (2 * N + 1)
  let d : ℝ := ((2 * N + 1).factorial : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨A / d, div_nonneg hA hd.le, ?_⟩
  intro h hh hg M
  unfold p731Rem
  change ‖h ^ (2 * N + 1) / d * p731CellMoment (p731J (2 * N + 1 + 1)) (2 * N + 1) h M‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (h ^ (2 * N + 1) / d),
    abs_of_nonneg (by positivity), pow_succ]
  calc
    _ = (h ^ (2 * N) / d) *
          (h * ‖p731CellMoment (p731J (2 * N + 1 + 1)) (2 * N + 1) h M‖) := by ring
    _ ≤ (h ^ (2 * N) / d) * A :=
      mul_le_mul_of_nonneg_left (hb h hh hg M) (by positivity)
    _ = _ := by ring

private lemma p731_range_Icc (F : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, F (n + 1)) = ∑ n ∈ Finset.Icc 1 N, F n := by
  have he : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := Finset.sum_range_succ' F N
  rw [he, Finset.sum_insert (by simp)] at h
  linarith only [h]

private lemma p731_boundary_end (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (p731Boundary n h) atTop
      (nhds (ch07Coefficient 3 ch07Chi3 (2 * (n + 1)) *
        ((2 * (n + 1) : ℕ) : ℝ) * h ^ (2 * (n + 1) - 1))) := by
  have ht := ((p731_Jend (2 * n + 2) h hh).sub_const (p731J (2 * n + 2) 0)).const_mul
    (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0)
  have he := p731_Jcoefficient (n + 1) (by omega)
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at he ⊢
  rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hv :
      (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0) *
        (0 - p731J (2 * n + 2) 0) =
      ch07Coefficient 3 ch07Chi3 (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) *
        h ^ (2 * n + 1) := by
    linear_combination h ^ (2 * n + 1) * he
  rw [hv] at ht
  exact ht

private lemma p731_derivative_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ‖((∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * h)) + 1 / (3 * h)) -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 3 ch07Chi3 (2 * n) *
          ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨C, hC, hb⟩ := p731_rem_bound N
  refine ⟨C, hC, ?_⟩
  intro h hh hg
  let D : ℕ → ℝ := fun n => ch07Coefficient 3 ch07Chi3 (2 * n) *
    ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)
  have hs : Summable (fun m : ℕ => p731J 1 (((m : ℝ) + 1) * h)) := by
    have hq : 0 < Real.exp (-h) := Real.exp_pos _
    have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
    have hgeom : Summable (fun m : ℕ => Real.exp (-h) ^ (m + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le hq1)
    apply hgeom.of_norm_bounded
    intro m
    rw [p731_Jone, ← p731_exp_index]
    exact entry_7_3_1_kernelSlope_bound _ (by positivity)
  have hS := hs.hasSum.tendsto_sum_nat
  have h0 := ((p731_Jend 0 h hh).sub_const (p731J 0 0)).div_const h
  have hM0 : Tendsto (fun M : ℕ => p731CellMoment (p731J 1) 0 h M) atTop
      (nhds ((0 - p731J 0 0) / h)) := by
    apply h0.congr
    intro M
    change (p731J 0 ((M : ℝ) * h) - p731J 0 0) / h = _
    apply (div_eq_iff hh.ne').2
    calc
      _ = h * p731CellMoment (p731J 1) 0 h M :=
        (p731_Jmoment_zero h M).symm
      _ = _ := by ring
  have hhalf := ((p731_Jend 1 h hh).sub_const (p731J 1 0)).div_const 2
  have hsum : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range N, p731Boundary n h M) atTop
      (nhds (∑ n ∈ Finset.range N, D (n + 1))) := by
    apply tendsto_finsetSum
    intro n hn
    exact p731_boundary_end n h hh
  have ht := (((hS.sub hM0).sub hhalf).sub hsum).norm
  have hnorm (M : ℕ) :
      ‖(∑ m ∈ Finset.range M, p731J 1 (((m : ℝ) + 1) * h)) -
        p731CellMoment (p731J 1) 0 h M -
        (p731J 1 ((M : ℝ) * h) - p731J 1 0) / 2 -
        (∑ n ∈ Finset.range N, p731Boundary n h M)‖ ≤ C * h ^ (2 * N) := by
    have he :
        (∑ m ∈ Finset.range M, p731J 1 (((m : ℝ) + 1) * h)) -
        p731CellMoment (p731J 1) 0 h M -
        (p731J 1 ((M : ℝ) * h) - p731J 1 0) / 2 -
        (∑ n ∈ Finset.range N, p731Boundary n h M) =
        p731Rem (2 * N + 1) h M := by
      linear_combination p731_finite_em N h M
    rw [he]
    exact hb h hh hg M
  have hle := le_of_tendsto' ht hnorm
  change ‖(∑' m : ℕ, p731J 1 (((m : ℝ) + 1) * h)) -
    (0 - p731J 0 0) / h - (0 - p731J 1 0) / 2 -
      (∑ n ∈ Finset.range N, D (n + 1))‖ ≤ C * h ^ (2 * N) at hle
  rw [p731_Kzero, p731_Konezero, p731_range_Icc D N, p731_Jone] at hle
  have he : (0 - (1 / 3 : ℝ)) / h = -(1 / (3 * h)) := by
    field_simp [hh.ne'] <;> ring
  rw [he, sub_neg_eq_add] at hle
  simp only [sub_self, zero_div, sub_zero] at hle
  exact hle

theorem entry_7_3_1_derivative_expansion (N : ℕ) (hN : 1 ≤ N) :
    (fun x : ℝ =>
        ((∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) + 1 / (3 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 3 ch07Chi3 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1)) := by
  obtain ⟨C, hC, hb⟩ := p731_derivative_bound N
  have hO : (fun x : ℝ =>
        ((∑' m : ℕ, entry731KernelSlope (((m : ℝ) + 1) * x)) + 1 / (3 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 3 ch07Chi3 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
      =O[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
    apply IsBigO.of_bound C
    have he := (p731_gap_limit 1).eventually
      (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [he, self_mem_nhdsWithin] with x hx hxpos
    have hx' : 0 < x := hxpos
    change (1 / 2 : ℝ) < (1 - Real.exp (-(1 : ℝ) * x)) / x at hx
    rw [neg_one_mul] at hx
    have hgap : x ≤ 2 * (1 - Real.exp (-x)) := by
      have hh := (lt_div_iff₀ hx').1 hx
      linarith
    rw [Real.norm_eq_abs (x ^ (2 * N)), abs_of_nonneg (pow_nonneg hx'.le _)]
    exact hb x hx' hgap
  exact hO.trans_isLittleO ((isLittleO_pow_pow (show 2 * N - 1 < 2 * N by omega)).mono
    (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds))

end



theorem entry_7_3_1_all_orders (N : ℕ) (hN : 1 ≤ N) :
    (fun x : ℝ => ch07OddG 3 ch07Chi3 x -
      ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 3 ch07Chi3 (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N)) :=
  entry_7_3_1_expansion_of_derivative N hN (entry_7_3_1_derivative_expansion N hN)



-- A separate real proof of the continued-fraction value.
open scoped Topology BigOperators

noncomputable section

private abbrev p731cfP (a b : ℝ) (n : ℕ) : ℝ :=
  RNotes.Upstream.finiteQPoch a b n

private lemma p731cfP_succ (a b : ℝ) (n : ℕ) :
    p731cfP a b (n + 1) = p731cfP a b n * (1 - a * b ^ n) :=
  RNotes.Upstream.finiteQPoch_succ a b n

private lemma p731cfP_succ_head (a b : ℝ) (n : ℕ) :
    p731cfP a b (n + 1) = (1 - a) * p731cfP (a * b) b n :=
  RNotes.finiteQPoch_succ_head a b n

private def p731cfInf (a b : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - a * b ^ j)

private lemma p731cf_factor_pos (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (j : ℕ) : 0 < 1 - a * b ^ j := by
  have h := mul_le_mul_of_nonneg_left (show b ^ j ≤ 1 from pow_le_one₀ hb.le hb1.le) ha
  linarith

private lemma p731cf_prod_log (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) ∧
      HasProd (fun j : ℕ => 1 - a * b ^ j)
        (Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j))) := by
  have hg : Summable (fun j : ℕ => a * b ^ j) :=
    (summable_geometric_of_lt_one hb.le hb1).mul_left a
  have hl : Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg.neg
  exact ⟨hl, Real.hasProd_of_hasSum_log (p731cf_factor_pos a b ha ha1 hb hb1) hl.hasSum⟩

private lemma p731cf_inf_pos (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) : 0 < p731cfInf a b := by
  unfold p731cfInf
  rw [(p731cf_prod_log a b ha ha1 hb hb1).2.tprod_eq]
  exact Real.exp_pos _

private lemma p731cf_inf_hasProd (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    HasProd (fun j : ℕ => 1 - a * b ^ j) (p731cfInf a b) :=
  (p731cf_prod_log a b ha ha1 hb hb1).2.multipliable.hasProd

private lemma p731cf_inf_cast (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    HasProd (fun j : ℕ => (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j)
      (p731cfInf a b : ℂ) := by
  refine ((p731cf_inf_hasProd a b ha ha1 hb hb1).map
    Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j =
    ((1 - a * b ^ j : ℝ) : ℂ)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]

private lemma p731cf_inf_head (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    p731cfInf a b = (1 - a) * p731cfInf (a * b) b := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb.le
  have hab1 : a * b < 1 :=
    ((mul_le_mul_of_nonneg_left hb1.le ha).trans_eq (mul_one a)).trans_lt ha1
  have htail : HasProd (fun j : ℕ => 1 - a * b ^ (j + 1)) (p731cfInf (a * b) b) := by
    refine (p731cf_inf_hasProd (a * b) b hab hab1 hb hb1).congr_fun ?_
    intro j
    change 1 - a * b ^ (j + 1) = 1 - (a * b) * b ^ j
    simp only [pow_succ' b j, mul_assoc]
  have hsplit := tprod_eq_zero_mul'
    (f := fun j : ℕ => 1 - a * b ^ j) htail.multipliable
  calc
    p731cfInf a b = (1 - a * b ^ 0) * (∏' j : ℕ, (1 - a * b ^ (j + 1))) := by
      unfold p731cfInf
      exact hsplit
    _ = _ := by rw [htail.tprod_eq, pow_zero, mul_one]

private lemma p731cf_poch_bridge (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    (qPochInf (a : ℂ) (b : ℂ)).re = p731cfInf a b := by
  unfold qPochInf
  rw [(p731cf_inf_cast a b ha ha1 hb hb1).tprod_eq, Complex.ofReal_re]

private lemma p731cf_fin_bounds (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (n : ℕ) :
    0 < p731cfP a b n ∧ p731cfP a b n ≤ 1 := by
  induction n with
  | zero => simp [p731cfP, RNotes.Upstream.finiteQPoch_zero]
  | succ n ih =>
      change 0 < RNotes.Upstream.finiteQPoch a b (n + 1) ∧
        RNotes.Upstream.finiteQPoch a b (n + 1) ≤ 1
      rw [RNotes.Upstream.finiteQPoch_succ]
      have hp := p731cf_factor_pos a b ha ha1 hb hb1 n
      have hf : 1 - a * b ^ n ≤ 1 := by
        linarith [mul_nonneg ha (pow_nonneg hb.le n)]
      exact ⟨mul_pos ih.1 hp,
        (mul_le_mul ih.2 hf hp.le zero_le_one).trans_eq (one_mul 1)⟩

private lemma p731cf_fin_lim (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (p731cfP a b) atTop (nhds (p731cfInf a b)) := by
  have h := (p731cf_inf_hasProd a b ha ha1 hb hb1).tendsto_prod_nat
  have he (n : ℕ) :
      (∏ i ∈ Finset.range n, (1 - a * b ^ i)) = p731cfP a b n :=
    (RNotes.finiteQPoch_eq_prod_range a b n).symm
  exact h.congr he

private lemma p731cf_fin_cast (a b : ℝ) (n : ℕ) :
    (p731cfP a b n : ℂ) = RNotes.Upstream.finiteQPoch (a : ℂ) (b : ℂ) n := by
  induction n with
  | zero => simp only [p731cfP, RNotes.Upstream.finiteQPoch_zero, Complex.ofReal_one]
  | succ n ih =>
      simp only [p731cfP, RNotes.Upstream.finiteQPoch_succ, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      rw [ih]


private lemma p731cf_inv_bound (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (p731cfP q q n)⁻¹ ≤ C := by
  have hQ : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact h1
  obtain ⟨C,hC0,hC⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound (q : ℂ) hQ
  refine ⟨C,hC0,?_⟩
  intro n
  have hp := (p731cf_fin_bounds q q hq.le h1 hq h1 n).1
  simpa only [← p731cf_fin_cast, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] using hC n

private def p731cfTri : ℕ → ℕ
  | 0 => 0
  | n+1 => p731cfTri n + n

private lemma p731cf_tri_eq (n : ℕ) :
    p731cfTri n + n = n * (n+1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RNotes.PartII.Chapter07.EulerExpansion.tri_succ, ← ih]
    rfl

private lemma p731cf_power (q : ℝ) (a b : ℕ) :
    (q^a)^b = (q^b)^a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm a b]

private def p731cfJ (q : ℝ) (r : ℕ) : ℝ :=
  p731cfP q q r / p731cfP (q^3) (q^3) r

private lemma p731cf_Jstep (q : ℝ) (hq : 0 < q) (h1 : q < 1) (r : ℕ) :
    p731cfJ q r =
      (1 + q^(r+1) + (q^(r+1))^2) * p731cfJ q (r+1) := by
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have hp := (p731cf_fin_bounds (q^3) (q^3) (pow_nonneg hq.le _) h3
    (pow_pos hq _) h3 r).1
  have ht : 1 - q^(r+1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq.le h1 (by omega))).ne'
  have ht3 : 1 - (q^(r+1))^3 ≠ 0 := by
    exact (sub_pos.mpr (pow_lt_one₀ (pow_nonneg hq.le _)
      (pow_lt_one₀ hq.le h1 (by omega)) (by decide))).ne'
  unfold p731cfJ
  rw [p731cfP_succ q q r, p731cfP_succ (q^3) (q^3) r,
    ← pow_succ' q r, ← pow_succ' (q^3) r, p731cf_power q 3 (r+1)]
  field_simp [hp.ne',ht,ht3] <;> ring

private lemma p731cf_Jbounds (q : ℝ) (hq : 0 < q) (h1 : q < 1) (r : ℕ) :
    0 ≤ p731cfJ q r ∧ p731cfJ q r ≤ 1 := by
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have hp (n : ℕ) : 0 ≤ p731cfJ q n :=
    div_nonneg (p731cf_fin_bounds q q hq.le h1 hq h1 n).1.le
      (p731cf_fin_bounds (q^3) (q^3) (pow_nonneg hq.le _) h3
        (pow_pos hq _) h3 n).1.le
  refine ⟨hp r,?_⟩
  induction r with
  | zero => simp [p731cfJ,p731cfP,RNotes.Upstream.finiteQPoch_zero]
  | succ r ih =>
    have h := p731cf_Jstep q hq h1 r
    have hD : 1 ≤ 1+q^(r+1)+(q^(r+1))^2 := by
      nlinarith [pow_nonneg hq.le (r+1),sq_nonneg (q^(r+1))]
    calc
      p731cfJ q (r+1) = 1*p731cfJ q (r+1) := by ring
      _ ≤ (1+q^(r+1)+(q^(r+1))^2)*p731cfJ q (r+1) :=
        mul_le_mul_of_nonneg_right hD (hp _)
      _ = p731cfJ q r := h.symm
      _ ≤ 1 := ih

private def p731cfW (q z : ℝ) (r : ℕ) : ℝ :=
  (-1:ℝ)^r * (q^3)^p731cfTri r * (z^2)^r / p731cfP q q r

private lemma p731cf_Wscale (q z : ℝ) (r : ℕ) :
    p731cfW q (q*z) r = (q^r)^2*p731cfW q z r := by
  unfold p731cfW
  rw [mul_pow q z 2, mul_pow, p731cf_power q 2 r]
  ring

private lemma p731cf_Wstep (q z : ℝ) (hq : 0 < q) (h1 : q < 1) (r : ℕ) :
    p731cfW q z (r+1) * (1-q^(r+1)) = -(q^r)^3*z^2*p731cfW q z r := by
  have hp := (p731cf_fin_bounds q q hq.le h1 hq h1 r).1
  have ht : 1-q^(r+1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq.le h1 (by omega))).ne'
  unfold p731cfW
  rw [show p731cfTri (r+1) = p731cfTri r+r from rfl,
    pow_add (q^3) (p731cfTri r) r, pow_succ (-1:ℝ) r, pow_succ (z^2) r,
    p731cfP_succ q q r, ← pow_succ' q r, p731cf_power q 3 r]
  field_simp [hp.ne',ht] <;> ring

private def p731cfTerm (q : ℝ) (j r : ℕ) : ℝ :=
  p731cfW q (q^(j+1)) r * p731cfJ q (j+r)

private def p731cfAux (q : ℝ) (j r : ℕ) : ℝ :=
  (1-q^r)*(1+q^r+q^(j+1)*q^r+(q^(j+1)*q^r)^2) *
    p731cfW q (q^(j+1)) r * p731cfJ q (j+r+1)

private def p731cfU (q : ℝ) (j : ℕ) : ℝ :=
  ∑' r : ℕ, p731cfTerm q j r

private lemma p731cf_telescope_algebra (q z t A B C W V : ℝ)
    (hA : A = (1+z*t+(z*t)^2)*B)
    (hB : B = (1+q*(z*t)+(q*(z*t))^2)*C)
    (hW : V*(1-q*t) = -t^3*z^2*W) :
    W*A-(1+z)*(t^2*W*B)+q*z^2*(t^2*(t^2*W)*C) =
      (1-t)*(1+t+z*t+(z*t)^2)*W*B -
        (1-q*t)*(1+q*t+z*(q*t)+(z*(q*t))^2)*V*C := by
  rw [hA,hB]
  linear_combination (1+q*t+q*(z*t)+(q*(z*t))^2)*C*hW

private lemma p731cf_telescope (q : ℝ) (hq : 0 < q) (h1 : q < 1)
    (j r : ℕ) :
    p731cfTerm q j r - (1+q^(j+1))*p731cfTerm q (j+1) r +
      q*(q^(j+1))^2*p731cfTerm q (j+2) r =
        p731cfAux q j r-p731cfAux q j (r+1) := by
  let z := q^(j+1)
  let t := q^r
  have hz1 : q^(j+1+1) = q*z := pow_succ' q (j+1)
  have hz2 : q^(j+2+1) = q*(q*z) := by
    rw [show j+2+1=(j+1+1)+1 by omega,pow_succ',hz1]
  have ht : q^(r+1) = q*t := pow_succ' q r
  have hzt : q^(j+r+1) = z*t := by
    dsimp only [z,t]
    rw [show j+r+1=(j+1)+r by omega,pow_add]
  have hzt' : q^(j+r+1+1) = q*(z*t) := by rw [pow_succ',hzt]
  have hA := p731cf_Jstep q hq h1 (j+r)
  have hB := p731cf_Jstep q hq h1 (j+r+1)
  rw [hzt] at hA
  rw [hzt'] at hB
  have hW := p731cf_Wstep q z hq h1 r
  rw [ht] at hW
  change _ = -(t^3)*z^2*p731cfW q z r at hW
  unfold p731cfTerm p731cfAux
  rw [hz1,hz2,ht,p731cf_Wscale,p731cf_Wscale q (q*z) r,
    p731cf_Wscale q z r]
  simp only [show j+1+r=j+r+1 by omega,show j+2+r=j+r+2 by omega,
    show j+(r+1)=j+r+1 by omega,show j+(r+1)+1=j+r+2 by omega]
  change p731cfW q z r*p731cfJ q (j+r) -
    (1+z)*(t^2*p731cfW q z r*p731cfJ q (j+r+1)) +
      q*z^2*(t^2*(t^2*p731cfW q z r)*p731cfJ q (j+r+2)) = _
  exact p731cf_telescope_algebra q z t _ _ _ _ _ hA hB hW

private lemma p731cf_zbound (q : ℝ) (hq : 0 < q) (h1 : q < 1) (j : ℕ) :
    0 ≤ q^(j+1) ∧ q^(j+1) ≤ q := by
  refine ⟨pow_nonneg hq.le _,?_⟩
  rw [pow_succ]
  exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le h1.le)

private lemma p731cf_Wbound (q z C : ℝ) (hq : 0 < q) (h1 : q < 1)
    (hz : 0 ≤ z) (hzq : z ≤ q) (hC : 0 ≤ C)
    (hP : ∀ r : ℕ, (p731cfP q q r)⁻¹ ≤ C) (r : ℕ) :
    ‖p731cfW q z r‖ ≤ C*q^r := by
  have hp := (p731cf_fin_bounds q q hq.le h1 hq h1 r).1
  have hz1 := hzq.trans h1.le
  have hz2 : z^2 ≤ q := (by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)] : z^2 ≤ z).trans hzq
  have hq3 : q^3 ≤ 1 := pow_le_one₀ hq.le h1.le
  have ha : (q^3)^p731cfTri r ≤ 1 := pow_le_one₀ (pow_nonneg hq.le _) hq3
  have hb : (z^2)^r ≤ q^r := pow_le_pow_left₀ (sq_nonneg z) hz2 r
  unfold p731cfW
  rw [div_eq_mul_inv]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_eq_abs,abs_of_nonneg hq.le,abs_of_nonneg hz,
    abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (1*q^r)*C := mul_le_mul
      (mul_le_mul ha hb (pow_nonneg (sq_nonneg z) _) zero_le_one)
      (hP r) (inv_nonneg.mpr hp.le) (by positivity)
    _ = _ := by ring

private lemma p731cf_Tbound (q C : ℝ) (hq : 0 < q) (h1 : q < 1)
    (hC : 0 ≤ C) (hP : ∀ r : ℕ, (p731cfP q q r)⁻¹ ≤ C) (j r : ℕ) :
    ‖p731cfTerm q j r‖ ≤ C*q^r := by
  have hz := p731cf_zbound q hq h1 j
  have hj := p731cf_Jbounds q hq h1 (j+r)
  unfold p731cfTerm
  rw [norm_mul,Real.norm_eq_abs (p731cfJ q (j+r)),abs_of_nonneg hj.1]
  exact (mul_le_mul (p731cf_Wbound q _ C hq h1 hz.1 hz.2 hC hP r)
    hj.2 hj.1 (by positivity)).trans_eq (mul_one _)

private lemma p731cf_Abound (q C : ℝ) (hq : 0 < q) (h1 : q < 1)
    (hC : 0 ≤ C) (hP : ∀ r : ℕ, (p731cfP q q r)⁻¹ ≤ C) (j r : ℕ) :
    ‖p731cfAux q j r‖ ≤ (4*C)*q^r := by
  let z := q^(j+1)
  let t := q^r
  have hz := p731cf_zbound q hq h1 j
  have hz0 : 0 ≤ z := hz.1
  have hz1 : z ≤ 1 := hz.2.trans h1.le
  have ht0 : 0 ≤ t := pow_nonneg hq.le _
  have ht1 : t ≤ 1 := pow_le_one₀ hq.le h1.le
  have hzt0 : 0 ≤ z*t := mul_nonneg hz0 ht0
  have hzt1 : z*t ≤ 1 := by
    calc
      z*t ≤ 1*t := mul_le_mul_of_nonneg_right hz1 ht0
      _ ≤ 1 := by simpa using ht1
  have hzt2 : (z*t)^2 ≤ 1 := pow_le_one₀ hzt0 hzt1
  have hk0 : 0 ≤ (1-t)*(1+t+z*t+(z*t)^2) :=
    mul_nonneg (sub_nonneg.mpr ht1) (by positivity)
  have hk : (1-t)*(1+t+z*t+(z*t)^2) ≤ 4 := by
    have hleft : 1-t ≤ (1:ℝ) := by linarith only [ht0]
    have hright : 1+t+z*t+(z*t)^2 ≤ (4:ℝ) := by
      nlinarith only [ht1,hzt1,hzt2]
    exact (mul_le_mul hleft hright (by positivity) zero_le_one).trans_eq
      (one_mul (4:ℝ))
  have hj := p731cf_Jbounds q hq h1 (j+r+1)
  change ‖(1-t)*(1+t+z*t+(z*t)^2)*p731cfW q z r*p731cfJ q (j+r+1)‖ ≤ _
  rw [norm_mul,norm_mul,Real.norm_eq_abs ((1-t)*(1+t+z*t+(z*t)^2)),
    abs_of_nonneg hk0,Real.norm_eq_abs (p731cfJ q (j+r+1)),abs_of_nonneg hj.1]
  calc
    _ ≤ (4*(C*q^r))*1 := mul_le_mul
      (mul_le_mul hk (p731cf_Wbound q z C hq h1 hz.1 hz.2 hC hP r)
        (norm_nonneg _) (by norm_num)) hj.2 hj.1 (by positivity)
    _ = _ := by ring

private lemma p731cf_summable (q : ℝ) (hq : 0 < q) (h1 : q < 1) (j : ℕ) :
    Summable (p731cfTerm q j) ∧ Summable (p731cfAux q j) := by
  obtain ⟨C,hC,hP⟩ := p731cf_inv_bound q hq h1
  have hgeo := summable_geometric_of_lt_one hq.le h1
  exact ⟨Summable.of_norm_bounded (hgeo.mul_left C)
      (p731cf_Tbound q C hq h1 hC hP j),
    Summable.of_norm_bounded (hgeo.mul_left (4*C))
      (p731cf_Abound q C hq h1 hC hP j)⟩

private lemma p731cf_Ubounded (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ‖p731cfU q j‖ ≤ C := by
  obtain ⟨C,hC,hP⟩ := p731cf_inv_bound q hq h1
  have hs := (summable_geometric_of_lt_one hq.le h1).mul_left C
  refine ⟨∑' r : ℕ, C*q^r, tsum_nonneg (fun r => by positivity),?_⟩
  intro j
  unfold p731cfU
  exact tsum_of_norm_bounded hs.hasSum (p731cf_Tbound q C hq h1 hC hP j)

private lemma p731cf_Urec (q : ℝ) (hq : 0 < q) (h1 : q < 1) (j : ℕ) :
    p731cfU q j - (1+q^(j+1))*p731cfU q (j+1) +
      q*(q^(j+1))^2*p731cfU q (j+2) = 0 := by
  have hA := (p731cf_summable q hq h1 j).2
  have hs0 := (p731cf_summable q hq h1 j).1
  have hs1 := ((p731cf_summable q hq h1 (j+1)).1).mul_left (1+q^(j+1))
  have hs2 := ((p731cf_summable q hq h1 (j+2)).1).mul_left (q*(q^(j+1))^2)
  have hA0 : p731cfAux q j 0 = 0 := by simp [p731cfAux]
  have hsum : (∑' r : ℕ, (p731cfAux q j r-p731cfAux q j (r+1))) = 0 := by
    rw [hA.tsum_sub ((summable_nat_add_iff 1).2 hA), hA.tsum_eq_zero_add,
      hA0,zero_add,sub_self]
  have ht : (∑' r : ℕ, (p731cfTerm q j r -
      (1+q^(j+1))*p731cfTerm q (j+1) r +
        q*(q^(j+1))^2*p731cfTerm q (j+2) r)) = 0 :=
    (tsum_congr (p731cf_telescope q hq h1 j)).trans hsum
  rw [(hs0.sub hs1).tsum_add hs2,hs0.tsum_sub hs1,tsum_mul_left,tsum_mul_left] at ht
  exact ht

private def p731cfEulerTerm (b a : ℝ) (r : ℕ) : ℝ :=
  (-1:ℝ)^r*b^p731cfTri r*a^r/p731cfP b b r

private lemma p731cf_euler (b a : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    HasSum (p731cfEulerTerm b a) (p731cfInf a b) := by
  have hbc : ‖(b:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact hb1
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have harg : ((a/b:ℝ):ℂ)*(b:ℂ)=(a:ℂ) := by
    rw [Complex.ofReal_div]
    exact div_mul_cancel₀ _ hb'
  have h := (RNotes.PartII.Chapter07.EulerExpansion.summable_eTerm
    (b:ℂ) ((a/b:ℝ):ℂ) hbc).hasSum
  change HasSum _ (RNotes.PartII.Chapter07.EulerExpansion.eSeries
    (b:ℂ) ((a/b:ℝ):ℂ)) at h
  rw [RNotes.PartII.Chapter07.EulerExpansion.eSeries_eq _ _ hbc,harg] at h
  change HasSum _ (qPochInf (a:ℂ) (b:ℂ)) at h
  have hr := Complex.hasSum_re h
  unfold qPochInf at hr
  rw [(p731cf_inf_cast a b ha ha1 hb hb1).tprod_eq,Complex.ofReal_re] at hr
  refine hr.congr_fun ?_
  intro r
  have he : (p731cfEulerTerm b a r : ℂ) =
      RNotes.PartII.Chapter07.EulerExpansion.eTerm (b:ℂ) ((a/b:ℝ):ℂ) r := by
    unfold p731cfEulerTerm RNotes.PartII.Chapter07.EulerExpansion.eTerm
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one,p731cf_fin_cast]
    rw [← p731cf_tri_eq r,pow_add,div_pow]
    have hh : (-1:ℂ)^r*(b:ℂ)^p731cfTri r*(a:ℂ)^r =
      (-1:ℂ)^r*((b:ℂ)^p731cfTri r*(b:ℂ)^r)*((a:ℂ)^r/(b:ℂ)^r) := by
      field_simp [pow_ne_zero r hb'] <;> ring
    rw [hh]
  rw [← he,Complex.ofReal_re]

private lemma p731cf_U0 (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    p731cfU q 0 = p731cfInf (q^2) (q^3) := by
  have h2 : q^2 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  unfold p731cfU
  rw [← (p731cf_euler (q^3) (q^2) (pow_pos hq _) h3
    (sq_nonneg q) h2).tsum_eq]
  apply tsum_congr
  intro r
  have hp := (p731cf_fin_bounds q q hq.le h1 hq h1 r).1
  have hp3 := (p731cf_fin_bounds (q^3) (q^3) (pow_nonneg hq.le _) h3
    (pow_pos hq _) h3 r).1
  simp only [p731cfTerm,Nat.zero_add,pow_one,p731cfW,p731cfJ,p731cfEulerTerm]
  field_simp [hp.ne',hp3.ne'] <;> ring

private lemma p731cf_U1_term (q : ℝ) (hq : 0 < q) (h1 : q < 1) (r : ℕ) :
    q*p731cfTerm q 1 r =
      p731cfEulerTerm (q^3) (q^2) (r+1)-p731cfEulerTerm (q^3) q (r+1) := by
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have hp := (p731cf_fin_bounds q q hq.le h1 hq h1 r).1
  have hp3 := (p731cf_fin_bounds (q^3) (q^3) (pow_nonneg hq.le _) h3
    (pow_pos hq _) h3 (r+1)).1
  unfold p731cfTerm p731cfW p731cfJ p731cfEulerTerm
  simp only [show 1+r=r+1 by omega]
  rw [p731cfP_succ q q r,show p731cfTri (r+1)=p731cfTri r+r from rfl,
    pow_add (q^3) (p731cfTri r) r,pow_succ (-1:ℝ) r,
    pow_succ (q^2) r,pow_succ q r,
    p731cf_power q 3 r,p731cf_power q 2 r,
    show ((q^2)^2)^r = ((q^r)^2)^2 by
      rw [p731cf_power (q^2) 2 r,p731cf_power q 2 r]]
  field_simp [hp.ne',hp3.ne'] <;> ring

private lemma p731cf_U1 (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    q*p731cfU q 1 = p731cfInf (q^2) (q^3)-p731cfInf q (q^3) := by
  have h2 : q^2 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have hA := p731cf_euler (q^3) (q^2) (pow_pos hq _) h3 (sq_nonneg q) h2
  have hB := p731cf_euler (q^3) q (pow_pos hq _) h3 hq.le h1
  have h := (hA.summable.sub hB.summable).tsum_eq_zero_add
  have h0 : p731cfEulerTerm (q^3) (q^2) 0-p731cfEulerTerm (q^3) q 0=0 := by
    simp [p731cfEulerTerm,p731cfTri,p731cfP,RNotes.Upstream.finiteQPoch_zero]
  rw [h0,zero_add] at h
  have he : (∑' r : ℕ, q*p731cfTerm q 1 r) =
      ∑' r : ℕ, (p731cfEulerTerm (q^3) (q^2) (r+1) -
        p731cfEulerTerm (q^3) q (r+1)) :=
    tsum_congr (p731cf_U1_term q hq h1)
  rw [tsum_mul_left] at he
  change q*p731cfU q 1 = _ at he
  rw [← h,hA.summable.tsum_sub hB.summable,hA.tsum_eq,hB.tsum_eq] at he
  exact he

private lemma p731cf_ratio (x : ℝ) (hx : 0 < x) :
    ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 3 x)
      ((ch07Product 3 ch07Chi3 x : ℝ) : ℂ) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 : q^2 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  have h3 : q^3 < 1 := pow_lt_one₀ hq.le h1 (by decide)
  let U := p731cfU q
  let D := U 0-q*U 1
  have hU0 : U 0 = p731cfInf (q^2) (q^3) := p731cf_U0 q hq h1
  have hDval : D = p731cfInf q (q^3) := by
    dsimp only [D,U] at *
    rw [p731cf_U0 q hq h1,p731cf_U1 q hq h1]
    ring
  have hD : 0 < D := by
    rw [hDval]
    exact p731cf_inf_pos q (q^3) hq.le h1 (pow_pos hq _) h3
  have hExp (n : ℕ) : Real.exp ((n:ℝ)*x) = (q^n)⁻¹ := by
    dsimp only [q]
    rw [← p731_exp_pow x n,← Real.exp_neg]
    congr 1 <;> ring
  let E := fun n : ℕ => p731_P x n*D-p731_Q x n*U 0
  have hstep (n : ℕ) : E (n+2) =
      (1+Real.exp (((n+2:ℕ):ℝ)*x))*E (n+1)-E n := by
    dsimp only [E]
    change ((1+Real.exp (((n+2:ℕ):ℝ)*x))*p731_P x (n+1)-p731_P x n)*D -
      ((1+Real.exp (((n+2:ℕ):ℝ)*x))*p731_Q x (n+1)-p731_Q x n)*U 0 = _
    ring
  have hE (n : ℕ) : E n = -q^p731cfTri (n+2)*U (n+1) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      change 1*D-1*U 0 = -q^p731cfTri 2*U 1
      simp only [D,p731cfTri,pow_one] <;> ring
    | one =>
      have he : Real.exp x = q⁻¹ := by simpa only [Nat.cast_one,one_mul,pow_one] using hExp 1
      change (1+Real.exp x)*D-Real.exp x*U 0 = -q^p731cfTri 3*U 2
      rw [he]
      have hR := p731cf_Urec q hq h1 0
      change U 0-(1+q^1)*U 1+q*(q^1)^2*U 2=0 at hR
      simp only [pow_one] at hR
      calc
        _ = U 0-(1+q)*U 1 := by
          dsimp only [D]
          field_simp [hq.ne'] <;> ring
        _ = _ := by simp only [p731cfTri] <;> linear_combination hR
    | more n ih0 ih1 =>
      rw [hstep,ih1,ih0,hExp]
      change (1+(q^(n+2))⁻¹)*(-q^p731cfTri (n+3)*U (n+2)) -
        (-q^p731cfTri (n+2)*U (n+1)) = -q^p731cfTri (n+4)*U (n+3)
      have hp1 : q^p731cfTri (n+3) = q^p731cfTri (n+2)*q^(n+2) := by
        rw [show p731cfTri (n+3)=p731cfTri (n+2)+(n+2) from rfl,pow_add]
      have hp2 : q^p731cfTri (n+4) = q^p731cfTri (n+2)*q^(n+2)*q^(n+3) := by
        rw [show p731cfTri (n+4)=p731cfTri (n+3)+(n+3) from rfl,pow_add,hp1]
      rw [hp2,hp1]
      calc
        _ = q^p731cfTri (n+2)*(U (n+1)-(1+q^(n+2))*U (n+2)) := by
          field_simp [pow_ne_zero (n+2) hq.ne'] <;> ring
        _ = _ := by
          have hR := p731cf_Urec q hq h1 (n+1)
          change U (n+1)-(1+q^(n+2))*U (n+2)+q*(q^(n+2))^2*U (n+3)=0 at hR
          rw [show q^(n+3)=q*q^(n+2) from pow_succ' q (n+2)]
          linear_combination q^p731cfTri (n+2)*hR
  obtain ⟨C,hC,hU⟩ := p731cf_Ubounded q hq h1
  have hnorm (n : ℕ) : ‖p731_P x n/p731_Q x n-U 0/D‖ ≤ (C/D)*q^n := by
    have hQ := p731_Q_pos x hx n
    have he : p731_P x n/p731_Q x n-U 0/D=E n/(p731_Q x n*D) := by
      dsimp only [E]
      field_simp [hQ.ne',hD.ne'] <;> ring
    have hp : q^p731cfTri (n+2) ≤ q^n := by
      apply pow_le_pow_of_le_one hq.le h1.le
      change n ≤ p731cfTri (n+1)+(n+1)
      omega
    have hQ1 : D ≤ p731_Q x n*D := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (p731_Q_growth x hx n).1 hD.le
    rw [he,hE,norm_div,norm_mul,norm_neg,Real.norm_eq_abs (q^p731cfTri (n+2)),
      abs_of_nonneg (pow_nonneg hq.le _),Real.norm_eq_abs (p731_Q x n*D),
      abs_of_pos (mul_pos hQ hD)]
    calc
      _ ≤ (q^p731cfTri (n+2)*‖U (n+1)‖)/D :=
        div_le_div_of_nonneg_left (by positivity) hD hQ1
      _ ≤ (q^n*C)/D := div_le_div_of_nonneg_right
        (mul_le_mul hp (hU (n+1)) (norm_nonneg _) (pow_nonneg hq.le _)) hD.le
      _ = _ := by ring
  have ht0 : Tendsto (fun n : ℕ => (C/D)*q^n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul (C/D)
  have ht : Tendsto (fun n : ℕ => p731_P x n/p731_Q x n) atTop (nhds (U 0/D)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) hnorm ht0)
  have hv : U 0/D=ch07Product 3 ch07Chi3 x := by
    rw [hU0,hDval,p731_product_ratio]
    unfold ch07Poch
    rw [p731_exp_pow x 2,p731_exp_pow x 1,p731_exp_pow x 3,pow_one]
    change _ = (qPochInf ((q^2:ℝ):ℂ) ((q^3:ℝ):ℂ)).re /
      (qPochInf (q:ℂ) ((q^3:ℝ):ℂ)).re
    rw [p731cf_poch_bridge (q^2) (q^3) (sq_nonneg q) h2 (pow_pos hq _) h3,
      p731cf_poch_bridge q (q^3) hq.le h1 (pow_pos hq _) h3]
  rw [hv] at ht
  refine ⟨Eventually.of_forall (entry_7_3_1_continuants_nonzero x hx),?_⟩
  have htC := (Complex.continuous_ofReal.tendsto _).comp ht
  apply htC.congr
  intro n
  rw [ch07Convergent,p731_realPQ_cast]
  change ((p731_P x n/p731_Q x n:ℝ):ℂ) =
    (p731_P x n:ℂ)/(p731_Q x n:ℂ)
  exact Complex.ofReal_div _ _

theorem entry_7_3_1_first_conjunct (x : ℝ) (hx : 0 < x) :
    ch07PochConverges 3 x ∧
      ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 3 x)
        (((Real.Gamma (1 / 3 : ℝ) / Real.Gamma (2 / 3 : ℝ)) * Real.exp (ch07OddG 3 ch07Chi3 x) /
          (Real.rpow (3 * x) (1 / 3 : ℝ)) : ℝ) : ℂ) := by
  refine ⟨entry_7_3_1_poch_converges x hx,?_⟩
  rw [entry_7_3_1_normalized_product x hx]
  exact p731cf_ratio x hx

end


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped Topology BigOperators
theorem solution :
    (∀ x : ℝ, 0 < x → ch07PochConverges 3 x ∧
      ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 3 x)
        (((Real.Gamma (1 / 3 : ℝ) / Real.Gamma (2 / 3 : ℝ)) * Real.exp (ch07OddG 3 ch07Chi3 x) /
          (Real.rpow (3 * x) (1 / 3 : ℝ)) : ℝ) : ℂ)) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07OddG 3 ch07Chi3 x -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 3 ch07Chi3 (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  refine ⟨entry_7_3_1_first_conjunct, ?_⟩
  intro N hN
  exact entry_7_3_1_all_orders N hN
