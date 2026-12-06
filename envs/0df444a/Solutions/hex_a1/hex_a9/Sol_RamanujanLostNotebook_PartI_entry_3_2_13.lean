-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:20.549882+00:00
-- url     : https://prove2.me/submissions/3e5eea3d-6f26-48e7-a220-dc08878dd96f

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_41.hex_33.Def_RNotes_PartI_Chapter03_Entry_3_2_13
import Mathlib
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_13`

Title: Rogers modular equation 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.13, p. 93.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_13.entry_3_2_13` (real: `u = R q`, `v = R (q ^ 4)`, `0 < q < 1`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node is stated for complex `r` (or `q`) with `‖r‖ < 1`, using `r * ch03RRF (r ^ 5)` as `R(q)`; rnote proves only the real case `0 < q < 1` with the real `RNotes.PartI.Chapter02.R`. The node therefore does not follow from rnote except on the positive real segment (take `r = q^(1/5)`); the complex case needs a new proof. Here `v = r ^ 4 * ch03RRF (r ^ 20)`; `r = 0` is allowed.
Difference: extra conjuncts `ch03RRConverges (r ^ 5)`, `ch03RRConverges (r ^ 20)`.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

private theorem p3213_state (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero => simp [ch03Continuants, K]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K q 0 (n + 2), K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1)),
         (K q 1 (n + 1), K q 1 (n + 1) + q ^ (n + 2) * K q 1 n)) =
        ((K q 0 (n + 2), K q 0 (n + 3)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      have ha : K q 0 (n + 3) =
          K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1) := by
        simpa only [Nat.zero_add] using K_step q 0 (n + 1)
      have hb : K q 1 (n + 2) =
          K q 1 (n + 1) + q ^ (n + 2) * K q 1 n := by
        simpa only [show 1 + n + 1 = n + 2 by omega] using K_step q 1 n
      rw [ha, hb]

private theorem p3213_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      rrPolyH q n / rrPoly q (n + 1) := by
  rw [← K_eq_rrPolyH, ← K_eq_rrPoly]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, K]
  | succ n => rw [ch03Convergent, p3213_state q n]

private theorem p3213_fraction (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q ∧ ch03RRF q = rrUnitC q := by
  classical
  have he : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n + 1)) := by
    funext n
    exact p3213_convergent q n
  have ht : Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (𝓝 (rrUnitC q)) := by
    rw [he, ← H_div_G_eq_rrUnitC q hq]
    exact schur_quotient_tendsto q hq
  have hex : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 z) :=
    ⟨rrUnitC q, ht⟩
  have hv : ch03RRF q = rrUnitC q := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, hv⟩
  unfold ch03RRConverges
  rw [hv]
  exact ht

private theorem p3213_norm_pow (r : ℂ) (hr : ‖r‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖r ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr hn

/-- The holomorphic product expression in the fifth-root variable. -/
private noncomputable def p3213U (r : ℂ) : ℂ :=
  r * ((movingProduct 5 25 r * movingProduct 20 25 r) /
    (movingProduct 10 25 r * movingProduct 15 25 r))

private noncomputable def p3213V (r : ℂ) : ℂ := p3213U (r ^ 4)

/-- Polynomial residual in the common fifth-root parameter. -/
private noncomputable def p3213F (r : ℂ) : ℂ :=
  (p3213U r ^ 5 + p3213V r ^ 5) * (p3213U r * p3213V r - 1) +
    p3213U r ^ 5 * p3213V r ^ 5 + p3213U r * p3213V r -
    5 * p3213U r ^ 2 * p3213V r ^ 2 * (p3213U r * p3213V r - 1) ^ 2

private theorem p3213_U_eq (r : ℂ) :
    p3213U r = r * rrUnitC (r ^ 5) := by
  unfold p3213U rrUnitC movingProduct
  simp only [← pow_mul]

private theorem p3213_U_diff (r : ℂ) (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ p3213U r := by
  have hprod (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableAt ℂ (movingProduct a b) r :=
    differentiableAt_movingProduct a b ha hb hr
  have hn : DifferentiableAt ℂ
      (fun w => movingProduct 5 25 w * movingProduct 20 25 w) r :=
    (hprod 5 25 (by decide) (by decide)).mul
      (hprod 20 25 (by decide) (by decide))
  have hd : DifferentiableAt ℂ
      (fun w => movingProduct 10 25 w * movingProduct 15 25 w) r :=
    (hprod 10 25 (by decide) (by decide)).mul
      (hprod 15 25 (by decide) (by decide))
  have hd0 : movingProduct 10 25 r * movingProduct 15 25 r ≠ 0 :=
    mul_ne_zero (movingProduct_ne_zero 10 25 (by decide) (by decide) hr)
      (movingProduct_ne_zero 15 25 (by decide) (by decide) hr)
  unfold p3213U
  exact differentiableAt_id.mul (hn.div hd hd0)

private theorem p3213F_analytic :
    AnalyticOnNhd ℂ p3213F (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hn4 := p3213_norm_pow r hn 4 (by decide)
  have hu := p3213_U_diff r hn
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) r := differentiableAt_id
  have hv : DifferentiableAt ℂ p3213V r := by
    unfold p3213V
    exact (p3213_U_diff (r ^ 4) hn4).comp r (hid.pow 4)
  have hp : DifferentiableAt ℂ (fun w => p3213U w * p3213V w) r :=
    hu.mul hv
  have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) r := by
    fun_prop
  have hFive : DifferentiableAt ℂ (fun _ : ℂ => (5 : ℂ)) r := by
    fun_prop
  have hd : DifferentiableAt ℂ (fun w => p3213U w * p3213V w - 1) r :=
    hp.sub hOne
  have hf : DifferentiableAt ℂ p3213F r := by
    unfold p3213F
    exact (((((hu.pow 5).add (hv.pow 5)).mul hd).add
      ((hu.pow 5).mul (hv.pow 5))).add hp).sub
      (((hFive.mul (hu.pow 2)).mul (hv.pow 2)).mul (hd.pow 2))
  exact hf.differentiableWithinAt

private theorem p3213_R_cast (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (R (x ^ 5) : ℂ) = p3213U (x : ℂ) := by
  have h50 : 0 < x ^ 5 := pow_pos hx 5
  have h51 : x ^ 5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have ha : |x ^ 5| < 1 := by simpa only [abs_of_pos h50] using h51
  have hroot : (x ^ 5) ^ ((1 : ℝ) / 5) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [p3213_U_eq, R_eq_rrUnit _ h50 h51, hroot, Complex.ofReal_mul,
    rrUnitR_cast _ ha, Complex.ofReal_pow]

private theorem p3213F_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    p3213F (x : ℂ) = 0 := by
  have hx40 : 0 < x ^ 4 := pow_pos hx 4
  have hx41 : x ^ 4 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hx50 : 0 < x ^ 5 := pow_pos hx 5
  have hx51 : x ^ 5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hreal :
      (R (x ^ 5) ^ 5 + R ((x ^ 5) ^ 4) ^ 5) *
        (R (x ^ 5) * R ((x ^ 5) ^ 4) - 1) +
        R (x ^ 5) ^ 5 * R ((x ^ 5) ^ 4) ^ 5 +
        R (x ^ 5) * R ((x ^ 5) ^ 4) =
      5 * R (x ^ 5) ^ 2 * R ((x ^ 5) ^ 4) ^ 2 *
        (R (x ^ 5) * R ((x ^ 5) ^ 4) - 1) ^ 2 :=
    RNotes.PartI.Chapter03.Entry_3_2_13.entry_3_2_13 (x ^ 5) hx50 hx51
  have hu := p3213_R_cast x hx hx1
  have hv : (R ((x ^ 5) ^ 4) : ℂ) = p3213V (x : ℂ) := by
    simpa only [p3213V, Complex.ofReal_pow,
      show (x ^ 4) ^ 5 = (x ^ 5) ^ 4 by ring] using
      p3213_R_cast (x ^ 4) hx40 hx41
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hreal
  push_cast at hc
  rw [hu, hv] at hc
  unfold p3213F
  exact sub_eq_zero.mpr hc

private theorem p3213F_zero (r : ℂ) (hr : ‖r‖ < 1) : p3213F r = 0 := by
  have hcl : (0 : ℂ) ∈ closure
      ({w : ℂ | p3213F w = (fun _ : ℂ => (0 : ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (1 / 2)
    have hx : 0 < x := lt_min (by linarith) (by norm_num)
    have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
    have hxC0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(x : ℂ), ⟨p3213F_real x hx hx1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using hxC0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      exact hxε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := p3213F_analytic.eqOn_of_preconnected_of_mem_closure hzero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
  let u : ℂ := r * ch03RRF (r ^ 5)
  let v : ℂ := r ^ 4 * ch03RRF (r ^ 20)
  (ch03RRConverges (r ^ 5)) ∧
  (ch03RRConverges (r ^ 20)) ∧
  ((u ^ 5 + v ^ 5) * (u * v - 1) + u ^ 5 * v ^ 5 + u * v = 5 * u ^ 2 * v ^ 2 * (u * v - 1) ^ 2) := by
  dsimp only
  have hr5 := p3213_norm_pow r hr 5 (by decide)
  have hr20 := p3213_norm_pow r hr 20 (by decide)
  obtain ⟨hc5, hf5⟩ := p3213_fraction (r ^ 5) hr5
  obtain ⟨hc20, hf20⟩ := p3213_fraction (r ^ 20) hr20
  have hu : r * ch03RRF (r ^ 5) = p3213U r := by
    rw [hf5, p3213_U_eq]
  have hv : r ^ 4 * ch03RRF (r ^ 20) = p3213V r := by
    unfold p3213V
    rw [p3213_U_eq, show (r ^ 4) ^ 5 = r ^ 20 by ring, hf20]
  refine ⟨hc5, hc20, ?_⟩
  rw [hu, hv]
  exact sub_eq_zero.mp (p3213F_zero r hr)
