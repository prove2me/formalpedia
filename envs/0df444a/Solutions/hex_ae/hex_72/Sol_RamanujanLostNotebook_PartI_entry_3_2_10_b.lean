-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_10_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:45.157625+00:00
-- url     : https://prove2.me/submissions/82a7ce31-c5e6-40d2-bfa7-ae060b8289f5

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_10_b`

Title: Polynomial relation of fifth powers.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.10, p. 92.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_b` (real: `U = R q ^ 5`, `V = R (q^2) ^ 5`, `0 < q < 1`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node is stated for complex `r` (or `q`) with `‖r‖ < 1`, using `r * ch03RRF (r ^ 5)` as `R(q)`; rnote proves only the real case `0 < q < 1` with the real `RNotes.PartI.Chapter02.R`. The node therefore does not follow from rnote except on the positive real segment (take `r = q^(1/5)`); the complex case needs a new proof. Here `U = q * ch03RRF q ^ 5`, `V = q ^ 2 * ch03RRF (q ^ 2) ^ 5`, and `q = 0` is allowed.
Difference: extra conjuncts `ch03RRConverges q`, `ch03RRConverges (q ^ 2)`.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC rrUnitR H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)

/-- The four entries of the forward continuant state, at positive depth. -/
private theorem p3210b_state (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n+1) =
      ((K q 0 (n+1), K q 0 (n+2)), (K q 1 n, K q 1 (n+1))) := by
  induction n with
  | zero =>
    simp [ch03Continuants, K_step]
  | succ n ih =>
    rw [ch03Continuants, ih]
    change
      ((K q 0 (n+2), K q 0 (n+2) + q^(n+2) * K q 0 (n+1)),
        (K q 1 (n+1), K q 1 (n+1) + q^(n+2) * K q 1 n)) =
      ((K q 0 (n+2), K q 0 ((n+1)+2)),
        (K q 1 (n+1), K q 1 (n+2)))
    simp only [K_step q 0 (n+1), K_step q 1 n, Nat.zero_add,
      show 1+n+1 = n+2 by omega]

/-- Exact alignment, including the empty convergent and totalized division. -/
private theorem p3210b_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      rrPolyH q n / rrPoly q (n+1) := by
  rw [← K_eq_rrPolyH, ← K_eq_rrPoly]
  cases n with
  | zero =>
    simp [ch03Convergent, ch03Continuants]
  | succ n =>
    rw [ch03Convergent, p3210b_state]

/-- Actual convergence and identification of the selected limit. -/
private theorem p3210b_bridge (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q ∧ ch03RRF q = rrUnitC q := by
  have hfun : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n+1)) :=
    funext (p3210b_convergent q)
  have ht : Tendsto (ch03Convergent (fun k : ℕ => q ^ k))
      atTop (𝓝 (rrUnitC q)) := by
    rw [hfun, ← H_div_G_eq_rrUnitC q hq]
    exact schur_quotient_tendsto q hq
  classical
  have hex : ∃ w : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 w) :=
    ⟨rrUnitC q, ht⟩
  have he : ch03RRF q = rrUnitC q := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, he⟩
  unfold ch03RRConverges
  rw [he]
  exact ht

/-- Fifth power with the root eliminated; holomorphic also at zero. -/
private noncomputable def p3210bU (q : ℂ) : ℂ :=
  q * rrUnitC q ^ 5

private noncomputable def p3210bF (q : ℂ) : ℂ :=
  let u := p3210bU q
  let v := p3210bU (q^2)
  u * v ^ 2 * (u ^ 2 + v) + u ^ 2 - v +
    10 * u * v * (u * v - u + v + 1)

private theorem p3210b_unit_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ rrUnitC q := by
  have hfun : rrUnitC = (fun w : ℂ =>
      (movingProduct 1 5 w * movingProduct 4 5 w) /
        (movingProduct 2 5 w * movingProduct 3 5 w)) := by
    funext w
    simp only [rrUnitC, movingProduct, pow_one]
  rw [hfun]
  have hprod (a : ℕ) (ha : 1 ≤ a) :
      DifferentiableAt ℂ (movingProduct a 5) q :=
    differentiableAt_movingProduct a 5 ha (by decide) hq
  have hn : DifferentiableAt ℂ
      (fun w => movingProduct 1 5 w * movingProduct 4 5 w) q :=
    (hprod 1 (by decide)).mul (hprod 4 (by decide))
  have hd : DifferentiableAt ℂ
      (fun w => movingProduct 2 5 w * movingProduct 3 5 w) q :=
    (hprod 2 (by decide)).mul (hprod 3 (by decide))
  have hd0 : movingProduct 2 5 q * movingProduct 3 5 q ≠ 0 :=
    mul_ne_zero (movingProduct_ne_zero 2 5 (by decide) (by decide) hq)
      (movingProduct_ne_zero 3 5 (by decide) (by decide) hq)
  exact hn.div hd hd0

private theorem p3210b_U_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ p3210bU q := by
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) q := differentiableAt_id
  unfold p3210bU
  exact hid.mul ((p3210b_unit_diff q hq).pow 5)

private theorem p3210bF_analytic :
    AnalyticOnNhd ℂ p3210bF (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  have hn : ‖q‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  have hn2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hn (by decide)
  have hu := p3210b_U_diff q hn
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) q := differentiableAt_id
  have hv : DifferentiableAt ℂ (fun w => p3210bU (w^2)) q := by
    have hs : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) q := by
      exact hid.pow 2
    change DifferentiableAt ℂ (p3210bU ∘ (fun w : ℂ => w ^ 2)) q
    exact (p3210b_U_diff (q^2) hn2).comp q hs
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) q :=
    differentiableAt_const (1 : ℂ)
  have h10 : DifferentiableAt ℂ (fun _ : ℂ => (10 : ℂ)) q :=
    differentiableAt_const (10 : ℂ)
  have hf : DifferentiableAt ℂ p3210bF q := by
    unfold p3210bF
    exact ((((hu.mul (hv.pow 2)).mul ((hu.pow 2).add hv)).add
      (hu.pow 2)).sub hv).add
      (((h10.mul hu).mul hv).mul ((((hu.mul hv).sub hu).add hv).add h1))
  exact hf.differentiableWithinAt

/-- On the positive real interval the fifth powers agree with Chapter 2. -/
private theorem p3210b_U_cast (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (R x : ℂ)^5 = p3210bU (x : ℂ) := by
  have habs : |x| < 1 := by simpa only [abs_of_pos hx] using hx1
  have hroot : (x^((1 : ℝ)/5))^(5 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hR : R x ^ 5 = x * rrUnitR x ^ 5 := by
    rw [R_eq_rrUnit x hx hx1, mul_pow, hroot]
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hR
  push_cast at hc
  rw [rrUnitR_cast x habs] at hc
  exact hc

private theorem p3210bF_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    p3210bF (x : ℂ) = 0 := by
  have hx20 : 0 < x^2 := pow_pos hx 2
  have hx21 : x^2 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hp := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_b x hx hx1
  dsimp only at hp
  have hu := p3210b_U_cast x hx hx1
  have hv : (R (x^2) : ℂ)^5 = p3210bU ((x : ℂ)^2) := by
    simpa only [Complex.ofReal_pow] using p3210b_U_cast (x^2) hx20 hx21
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hp
  push_cast at hc
  rw [hu, hv] at hc
  exact hc

/-- The analytic identity theorem applies using positive real zeros tending to zero. -/
private theorem p3210bF_zero (q : ℂ) (hq : ‖q‖ < 1) :
    p3210bF q = 0 := by
  have hcl : (0 : ℂ) ∈ closure
      ({w : ℂ | p3210bF w = (fun _ : ℂ => (0 : ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (1 / 2)
    have hx : 0 < x := lt_min (by linarith) (by norm_num)
    have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
    have hxC0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(x : ℂ), ⟨p3210bF_real x hx hx1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using hxC0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      exact hxε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := p3210bF_analytic.eqOn_of_preconnected_of_mem_closure hzero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hq)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC rrUnitR H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
  let u : ℂ := q * ch03RRF q ^ 5
  let v : ℂ := q ^ 2 * ch03RRF (q ^ 2) ^ 5
  (ch03RRConverges q) ∧
  (ch03RRConverges (q ^ 2)) ∧
  (u * v ^ 2 * (u ^ 2 + v) + u ^ 2 - v + 10 * u * v * (u * v - u + v + 1) = 0) := by
  dsimp only
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨hc, hf⟩ := p3210b_bridge q hq
  obtain ⟨hc2, hf2⟩ := p3210b_bridge (q^2) hq2
  refine ⟨hc, hc2, ?_⟩
  rw [hf, hf2]
  exact p3210bF_zero q hq
