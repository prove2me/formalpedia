-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:22:06.222572+00:00
-- url     : https://prove2.me/submissions/9d5c2cbb-6807-459e-ab9f-faea4d96a897

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_fa.hex_03.Def_RNotes_PartI_Chapter03_Entry_3_2_12
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_12`

Title: Rogers modular equation -1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.12, p. 93, eq. (3.2.16).
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_12.entry_3_2_12` (real: `u = R q`, `v = S q`, `0 < q < 1`; it wraps `RNotes.PartI.Chapter03.entry_3_2_12`, but in `RRSignedDegreeTwo.lean` that theorem is declared after `end RNotes.PartI.Chapter03.RRSignedDegreeTwo`, i.e. at the root as `entry_3_2_12`, so the reference may not resolve; unchecked); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node is stated for complex `r` (or `q`) with `‖r‖ < 1`, using `r * ch03RRF (r ^ 5)` as `R(q)`; rnote proves only the real case `0 < q < 1` with the real `RNotes.PartI.Chapter02.R`. The node therefore does not follow from rnote except on the positive real segment (take `r = q^(1/5)`); the complex case needs a new proof. Here `v = r * ch03RRF (-(r ^ 5))`; on the real segment this is rnote `S q = -R(-q)` (approximants `srApprox`, see
`RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_ofReal`).
Difference: extra conjuncts `ch03RRConverges (r ^ 5)`, `ch03RRConverges (-(r ^ 5))`.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
Note: the rnote module `RNotes.PartI.Chapter03.Entry_3_2_12` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open Filter Set
open scoped Topology
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC rrUnitR_cast H_div_G_eq_rrUnitC R_eq_rrUnit S_eq_rrUnit)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

/-- The platform state after n+1 partial numerators, with both
continuant indices accounted for. The exceptional initial B_{-1}=0
is absorbed in the base case. -/
private lemma p2m_continuants_succ (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q^k) (n+1) =
      ((K q 0 (n+1), K q 0 (n+2)),
        (K q 1 n, K q 1 (n+1))) := by
  induction n with
  | zero =>
      simp [ch03Continuants, K]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K q 0 (n+2), K q 0 (n+2)+q^(n+2)*K q 0 (n+1)),
          (K q 1 (n+1), K q 1 (n+1)+q^(n+2)*K q 1 n)) =
        ((K q 0 (n+2), K q 0 (n+3)),
          (K q 1 (n+1), K q 1 (n+2)))
      rw [K_step q 0 (n+1), K_step q 1 n] <;>
        simp only [Nat.zero_add, show 1+n+1=n+2 by omega]

private lemma p2m_convergent_eq (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q^k) n =
      rrPolyH q n / rrPoly q (n+1) := by
  rw [← K_eq_rrPolyH q n, ← K_eq_rrPoly q (n+1)]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, K]
  | succ n => rw [ch03Convergent, p2m_continuants_succ q n]

private lemma p2m_rr_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q^k)) atTop
      (𝓝 (H q / G q)) := by
  have he : ch03Convergent (fun k : ℕ => q^k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n+1)) :=
    funext (p2m_convergent_eq q)
  rw [he]
  exact schur_quotient_tendsto q hq

private lemma p2m_rr_converges (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q := by
  classical
  have hex : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q^k)) atTop (𝓝 z) :=
    ⟨H q / G q, p2m_rr_tendsto q hq⟩
  unfold ch03RRConverges ch03RRF ch03SequenceValue
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma p2m_rr_value (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = rrUnitC q := by
  have ht := p2m_rr_converges q hq
  change Tendsto (ch03Convergent (fun k : ℕ => q^k))
    atTop (𝓝 (ch03RRF q)) at ht
  exact (tendsto_nhds_unique ht (p2m_rr_tendsto q hq)).trans
    (H_div_G_eq_rrUnitC q hq)

private lemma p2m_unit_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ rrUnitC q := by
  have h1 := differentiableAt_movingProduct 1 5 (by decide) (by decide) hq
  have h2 := differentiableAt_movingProduct 2 5 (by decide) (by decide) hq
  have h3 := differentiableAt_movingProduct 3 5 (by decide) (by decide) hq
  have h4 := differentiableAt_movingProduct 4 5 (by decide) (by decide) hq
  have hn2 := movingProduct_ne_zero 2 5 (by decide) (by decide) hq
  have hn3 := movingProduct_ne_zero 3 5 (by decide) (by decide) hq
  have hd := (h1.mul h4).div (h2.mul h3) (mul_ne_zero hn2 hn3)
  have he : rrUnitC = (fun z : ℂ =>
      movingProduct 1 5 z * movingProduct 4 5 z /
        (movingProduct 2 5 z * movingProduct 3 5 z)) := by
    funext z
    simp only [rrUnitC, movingProduct, RNotes.PartI.Chapter03.poch, pow_one]
  rw [he]
  exact hd

private noncomputable def p2mU (r : ℂ) : ℂ :=
  r * rrUnitC (r^5)

private noncomputable def p2mV (r : ℂ) : ℂ :=
  r * rrUnitC (-(r^5))

private noncomputable def p2mResidual (r : ℂ) : ℂ :=
  p2mU r * p2mV r * (p2mU r - p2mV r)^4 -
    p2mU r^2 * p2mV r^2 * (p2mU r - p2mV r)^2 +
    2 * p2mU r^3 * p2mV r^3 +
    (p2mU r - p2mV r) * (1 + p2mU r^5 * p2mV r^5)

private lemma p2m_pow_disk (r : ℂ) (hr : ‖r‖ < 1) :
    ‖r^5‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr (by decide)

private lemma p2m_residual_analytic :
    AnalyticOnNhd ℂ p2mResidual (Metric.ball (0:ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hnorm : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hp := p2m_pow_disk r hnorm
  have hn : ‖-(r^5)‖ < 1 := by simpa only [norm_neg] using hp
  have hpow : DifferentiableAt ℂ (fun z : ℂ => z^5) r := by fun_prop
  have hneg : DifferentiableAt ℂ (fun z : ℂ => -(z^5)) r := hpow.neg
  have hu : DifferentiableAt ℂ p2mU r := by
    unfold p2mU
    have hc : DifferentiableAt ℂ (rrUnitC ∘ (fun z : ℂ => z^5)) r :=
      (p2m_unit_diff (r^5) hp).comp r hpow
    change DifferentiableAt ℂ (fun z : ℂ => rrUnitC (z^5)) r at hc
    exact differentiableAt_id.mul hc
  have hv : DifferentiableAt ℂ p2mV r := by
    unfold p2mV
    have hc : DifferentiableAt ℂ (rrUnitC ∘ (fun z : ℂ => -(z^5))) r :=
      (p2m_unit_diff (-(r^5)) hn).comp r hneg
    change DifferentiableAt ℂ (fun z : ℂ => rrUnitC (-(z^5))) r at hc
    exact differentiableAt_id.mul hc
  apply DifferentiableAt.differentiableWithinAt
  unfold p2mResidual
  first
  | fun_prop
  | exact
      ((((hu.mul hv).mul ((hu.sub hv).pow 4)).sub
        (((hu.pow 2).mul (hv.pow 2)).mul ((hu.sub hv).pow 2))).add
        ((differentiableAt_const.mul (hu.pow 3)).mul (hv.pow 3))).add
        ((hu.sub hv).mul (differentiableAt_const.add ((hu.pow 5).mul (hv.pow 5))))

/-- On the positive real radius, the polynomial is exactly the
existing real Entry 3.2.12, with q=t^5. -/
private lemma p2m_residual_real (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    p2mResidual (t:ℂ) = 0 := by
  let q : ℝ := t^5
  have hq0 : 0 < q := pow_pos ht 5
  have hq1 : q < 1 := pow_lt_one₀ ht.le ht1 (by decide)
  have ha : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  have han : |-q| < 1 := by simpa only [abs_neg] using ha
  have hroot : q^((1:ℝ)/5) = t := by
    dsimp [q]
    rw [← Real.rpow_natCast_mul ht.le 5 ((1:ℝ)/5)] <;> norm_num
  have hu : p2mU (t:ℂ) = (RNotes.PartI.Chapter02.R q : ℂ) := by
    unfold p2mU
    rw [← Complex.ofReal_pow]
    change (t:ℂ)*rrUnitC (q:ℂ) = _
    rw [← rrUnitR_cast q ha, R_eq_rrUnit q hq0 hq1, hroot, Complex.ofReal_mul]
  have hv : p2mV (t:ℂ) = (RNotes.PartI.Chapter02.S q : ℂ) := by
    unfold p2mV
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg]
    change (t:ℂ)*rrUnitC ((-q:ℝ):ℂ) = _
    rw [← rrUnitR_cast (-q) han, S_eq_rrUnit q hq0 hq1, hroot, Complex.ofReal_mul]
  have h := RNotes.PartI.Chapter03.Entry_3_2_12.entry_3_2_12 q hq0 hq1
  dsimp only at h
  unfold p2mResidual
  rw [hu,hv]
  exact_mod_cast h

/-- Apply the complex identity principle at the interior accumulation
point zero, using strictly positive real zeros approaching it. -/
private lemma p2m_residual_zero (r : ℂ) (hr : ‖r‖ < 1) :
    p2mResidual r = 0 := by
  have hc : (0:ℂ) ∈ closure ({z : ℂ | p2mResidual z = 0} \ {(0:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hte : t < ε := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨(t:ℂ), ⟨p2m_residual_real t ht ht1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ht.ne'
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact hte
  have heq := p2m_residual_analytic.eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
    (by simp : (0:ℂ) ∈ Metric.ball (0:ℂ) 1) hc
  have hmem : r ∈ Metric.ball (0:ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  exact heq hmem

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Set
open scoped Topology
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC rrUnitR_cast H_div_G_eq_rrUnitC R_eq_rrUnit S_eq_rrUnit)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
  let u : ℂ := r * ch03RRF (r ^ 5)
  let v : ℂ := r * ch03RRF (-(r ^ 5))
  (ch03RRConverges (r ^ 5)) ∧
  (ch03RRConverges (-(r ^ 5))) ∧
  (u * v * (u - v) ^ 4 - u ^ 2 * v ^ 2 * (u - v) ^ 2 + 2 * u ^ 3 * v ^ 3 + (u - v) * (1 + u ^ 5 * v ^ 5) = 0) := by
  have hp := p2m_pow_disk r hr
  have hn : ‖-(r^5)‖ < 1 := by simpa only [norm_neg] using hp
  dsimp only
  refine ⟨p2m_rr_converges (r^5) hp, p2m_rr_converges (-(r^5)) hn, ?_⟩
  rw [p2m_rr_value (r^5) hp, p2m_rr_value (-(r^5)) hn]
  exact p2m_residual_zero r hr
