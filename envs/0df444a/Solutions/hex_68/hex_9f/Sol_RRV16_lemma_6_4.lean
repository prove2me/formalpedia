-- Prove2me | solution 1 for RRV16.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T20:03:47.334565+00:00
-- url     : https://prove2.me/submissions/2d48d00d-576d-4c46-add1-9995e4331b95

import Theorems.hex_ea.hex_a9.Thm_RRV16_theorem_3_4
import Theorems.hex_da.hex_1b.Thm_RRV16_lemma_4_6
import Theorems.hex_73.hex_c9.Thm_RRV16_theorem_4_1
import Theorems.hex_6c.hex_a0.Thm_RRV16_stopped_canonical_moment

open RRV16 MeasureTheory
open scoped ENNReal

-- Basic composition at zero failure probability bounds loss on every supported transcript.
private theorem rrv_always_path64 {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (k : ℕ) {v : S × List Y} (hv : v ∈ (view seed G (fun _ => True) false k).support) :
    let p := view seed G (fun _ => True) false k
    let q := view seed G (fun _ => True) true k
    q v ≠ 0 ∧ |Real.log ((p v).toReal / (q v).toReal)| ≤ (schedule (G v.1) v.2).sum := by
  classical
  let p := view seed G (fun _ => True) false k
  let q := view seed G (fun _ => True) true k
  let cap (u : S × List Y) := (schedule (G u.1) u.2).sum
  let bad := {u : S × List Y | (cap u : WithTop ℝ) < absLoss p q u}
  have hbasic := (theorem_3_4 k 0 0 le_rfl le_rfl).1 S Y seed G
  have hzero : p.toOuterMeasure bad = 0 := by
    change p.toOuterMeasure bad ≤ ENNReal.ofReal 0 at hbasic
    rw [ENNReal.ofReal_zero] at hbasic
    exact le_antisymm hbasic bot_le
  have hcap : absLoss p q v ≤ (cap v : WithTop ℝ) :=
    le_of_not_gt (fun h => Set.disjoint_left.mp ((p.toOuterMeasure_apply_eq_zero_iff bad).mp hzero) hv h)
  have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
  have hq : q v ≠ 0 := by
    intro hz
    simp [absLoss, hp, hz] at hcap
  refine ⟨hq, ?_⟩
  simpa [cap, absLoss, hp, hq] using hcap

-- Bound the predictable conditional drift by the sum of per-round drift bounds.
private theorem rrv_compensator_bounds {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) :
    0 ≤ stoppedCompensator G b h ∧ stoppedCompensator G b h ≤ drift (schedule G h) := by
  constructor
  · apply List.sum_nonneg
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact le_max_left _ _
  · unfold stoppedCompensator drift schedule
    rw [List.map_map]
    apply List.sum_le_sum
    intro i _
    apply max_le
    · exact div_nonneg (mul_nonneg (G.eps_nonneg _)
        (sub_nonneg.mpr (Real.one_le_exp (G.eps_nonneg _)))) (by norm_num)
    · exact lemma_4_6 G b _

private theorem rrv_energy_nonneg (es : List ℝ) : 0 ≤ energy es := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  exact sq_nonneg _

private theorem rrv_sum_eq_zero_of_energy_zero (es : List ℝ) (hz : energy es = 0) :
    es.sum = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change a ^ 2 + energy es = 0 at hz
    have htail := rrv_energy_nonneg es
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    subst a
    simp_all

-- Apply fixed-scale concentration on the positive-energy portion of a discrete law.
private theorem rrv_pmf_lintegral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : PMF T) (f : T → ℝ≥0∞) :
    (∫⁻ v, f v ∂p.toMeasure) = ∑' v, p v * f v := by
  classical
  calc
    _ = ∫⁻ v in p.support, f v ∂p.toMeasure := by rw [p.restrict_toMeasure_support]
    _ = ∑' v : p.support, p v * f v := by
      rw [lintegral_countable f p.support_countable]
      congr 1 with v
      rw [p.toMeasure_apply_singleton v (measurableSet_singleton _), mul_comm]
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset (f := fun v : T => p v * f v) (s := p.support)
      intro v hv
      by_contra hn
      exact hv (by simp [(p.apply_eq_zero_iff v).mpr hn])

private theorem rrv_positive_energy_tail {T : Type} (p : PMF T) (A V : T → ℝ)
    (hV : ∀ v, 0 ≤ V v)
    (hm : ∀ u : ℝ, (∑' v, p v * ENNReal.ofReal (Real.exp (u * A v - u ^ 2 / 2 * V v))) ≤ 1)
    (δ x : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1 / Real.exp 1) (hx : 0 < x) :
    p.toOuterMeasure {v | 0 < V v ∧ RRV16.radius (V v) x (Real.log (1 / δ)) ≤ |A v|} ≤
      ENNReal.ofReal δ := by
  classical
  let : MeasurableSpace T := ⊤
  let B (v : T) := if 0 < V v then Real.sqrt (V v) else 1
  have hpos (v) : 0 < B v := by
    dsimp [B]
    split_ifs with hv
    · exact Real.sqrt_pos.2 hv
    · norm_num
  have hlarge (v) : V v ≤ B v ^ 2 := by
    dsimp [B]
    split_ifs with hv
    · rw [Real.sq_sqrt (hV v)]
    · linarith [hV v]
  let F (u : ℝ) (v : T) := Real.exp (u * A v - u ^ 2 / 2 * B v ^ 2)
  have hlin (u : ℝ) : (∫⁻ v, ENNReal.ofReal (F u v) ∂p.toMeasure) ≤ 1 := by
    rw [rrv_pmf_lintegral]
    refine le_trans (ENNReal.tsum_le_tsum (fun v => ?_)) (hm u)
    apply mul_le_mul_right (a := p v)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hlarge v) (by positivity)) _
  have hnonneg (u : ℝ) : 0 ≤ᵐ[p.toMeasure] F u :=
    Filter.Eventually.of_forall (fun v => (Real.exp_pos _).le)
  have hint (u : ℝ) : Integrable (F u) p.toMeasure :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnonneg u)).2 ((hlin u).trans_lt (by simp))⟩
  have hcanon (u : ℝ) : (∫ v, F u v ∂p.toMeasure) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hint u) (hnonneg u), ENNReal.ofReal_one]
    exact hlin u
  have ht := RRV16.theorem_4_1 p.toMeasure A B Measurable.of_discrete Measurable.of_discrete
    (Filter.Eventually.of_forall hpos) hint hcanon δ x hd hd' hx
  apply le_trans (p.toOuterMeasure_apply_le_toMeasure_apply _)
  apply le_trans (measure_mono (t := {v | Real.sqrt ((B v ^ 2 + x) *
      (2 + Real.log (B v ^ 2 / x + 1)) * Real.log (1 / δ)) ≤ |A v|}) ?_)
  · simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal ht
  · intro v hv
    rcases hv with ⟨hvv, hr⟩
    simpa [B, hvv, Real.sq_sqrt (hV v), RRV16.radius, add_comm (1 : ℝ) (V v / x)] using hr

-- The confidence level δ/2 produces the stated logarithm log(2/δ).
private theorem rrv_fixed_tail64 {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (k : ℕ) (δ x : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / Real.exp 1) (hx : 0 < x) :
    let p := view seed G (fun _ => True) false k
    let q := view seed G (fun _ => True) true k
    let V (v : S × List Y) := energy (schedule (G v.1) v.2)
    p.toOuterMeasure {v | 0 < V v ∧
      radius (V v) x (Real.log (2 / δ)) ≤ |centeredLoss p q G false v|} ≤ ENNReal.ofReal δ := by
  let p := view seed G (fun _ => True) false k
  let q := view seed G (fun _ => True) true k
  let V (v : S × List Y) := energy (schedule (G v.1) v.2)
  have ht := rrv_positive_energy_tail p (centeredLoss p q G false) V
    (fun v => rrv_energy_nonneg (schedule (G v.1) v.2))
    (stopped_canonical_moment seed G (fun _ => True) false k)
    (δ / 2) x (by positivity) (by linarith) hx
  have hq : 1 / (δ / 2) = 2 / δ := by ring
  rw [hq] at ht
  exact ht.trans (ENNReal.ofReal_le_ofReal (by linarith))

-- Under the always-allow policy, an odometer failure forces a centered-loss tail event.
theorem solution (k : ℕ) (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) :
    IsOdometer k δ (fun es => ↑(drift es + radius (energy es) x (Real.log (2 / δ)))) := by
  classical
  intro S Y seed G
  let allow : List ℝ → Prop := fun _ => True
  let p := view seed G allow false k
  let q := view seed G allow true k
  let es (v : S × List Y) := schedule (G v.1) v.2
  let A := centeredLoss p q G false
  let R (v : S × List Y) := radius (energy (es v)) x (Real.log (2 / δ))
  have ht := rrv_fixed_tail64 seed G k δ x hδ hδ' hx
  change p.toOuterMeasure {v | ((drift (es v) + R v : ℝ) : WithTop ℝ) < absLoss p q v} ≤
    ENNReal.ofReal δ
  refine (p.toOuterMeasure_mono ?_).trans ht
  rintro v ⟨hbad, hv⟩
  obtain ⟨hq, hpath⟩ := rrv_always_path64 seed G k hv
  have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
  change q v ≠ 0 at hq
  change |Real.log ((p v).toReal / (q v).toReal)| ≤ (es v).sum at hpath
  change ((drift (es v) + R v : ℝ) : WithTop ℝ) < absLoss p q v at hbad
  have hlarge : drift (es v) + R v < |Real.log ((p v).toReal / (q v).toReal)| := by
    have heq : absLoss p q v = ↑|Real.log ((p v).toReal / (q v).toReal)| := by
      simp [absLoss, hp, hq]
    rw [heq] at hbad
    exact WithTop.coe_lt_coe.mp hbad
  obtain ⟨hc₀, hc⟩ := rrv_compensator_bounds (G v.1) false v.2
  change stoppedCompensator (G v.1) false v.2 ≤ drift (es v) at hc
  have hpos : 0 < energy (es v) := by
    by_contra! hn
    have hz := le_antisymm hn (rrv_energy_nonneg (es v))
    rw [rrv_sum_eq_zero_of_energy_zero (es v) hz] at hpath
    have hR : 0 ≤ R v := Real.sqrt_nonneg _
    linarith
  have hsplit : Real.log ((p v).toReal / (q v).toReal) =
      A v + stoppedCompensator (G v.1) false v.2 := by
    simp [A, centeredLoss]
  have htri := abs_add_le (A v) (stoppedCompensator (G v.1) false v.2)
  rw [← hsplit, abs_of_nonneg hc₀] at htri
  exact ⟨hpos, by change R v ≤ |A v|; linarith⟩
