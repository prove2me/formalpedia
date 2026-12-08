-- Prove2me | solution 1 for RRV16.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T18:41:22.935964+00:00
-- url     : https://prove2.me/submissions/85c32a59-33c3-42f9-8c85-d568e80f4fe6

import Theorems.hex_da.hex_1b.Thm_RRV16_lemma_4_6
import Theorems.hex_73.hex_c9.Thm_RRV16_theorem_4_1
import Theorems.hex_6c.hex_a0.Thm_RRV16_stopped_canonical_moment

open RRV16 MeasureTheory
open scoped ENNReal

private theorem rrv_schedule_snoc {Y : Type} (G : PureGame Y) (h : List Y) (y : Y) :
    schedule G (h ++ [y]) = schedule G h ++ [G.eps h] := by
  unfold schedule
  rw [List.length_append]
  simp only [List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
    List.take_append_of_le_length (le_refl h.length), List.take_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

private theorem rrv_run_allowed {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) (ht : t ∈ (run G allow b k h).support) :
    t = h ∨ allow (schedule G t) := by
  classical
  induction k generalizing h with
  | zero => exact Or.inl ((PMF.mem_support_pure_iff _ _).mp ht)
  | succ k ih =>
    rw [run] at ht
    split at ht
    · rename_i permit
      obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      rcases ih (h ++ [y]) hy with heq | ok
      · subst t
        exact Or.inr (by rwa [rrv_schedule_snoc])
      · exact Or.inr ok
    · exact Or.inl ((PMF.mem_support_pure_iff _ _).mp ht)

private theorem rrv_stopped_allowed {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) {v : S × List Y}
    (hv : v ∈ (view seed G allow b k).support) :
    v.2 = [] ∨ allow (schedule (G v.1) v.2) := by
  unfold view at hv
  obtain ⟨s, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact rrv_run_allowed (G s) allow b k [] h hh

private theorem rrv_run_dom {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) :
    run G allow b k h t ≤
      ENNReal.ofReal (Real.exp ((schedule G t).sum - (schedule G h).sum)) *
        run G allow (!b) k h t := by
  classical
  have hbase (h : List Y) : PMF.pure h t ≤
      ENNReal.ofReal (Real.exp ((schedule G t).sum - (schedule G h).sum)) * PMF.pure h t := by
    by_cases ht : t = h <;> simp [ht]
  induction k generalizing h with
  | zero => exact hbase h
  | succ k ih =>
    simp only [run]
    split
    · simp only [PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro y
      have hiy := ih (h ++ [y])
      rw [rrv_schedule_snoc, List.sum_append, List.sum_singleton] at hiy
      calc
        _ ≤ _ := mul_le_mul' (G.pure_dp b h y) hiy
        _ = _ := by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 3
          ring
    · exact hbase h

private theorem rrv_view_mass {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (s : S) (t : List Y) :
    view seed G allow b k (s,t) = seed s * run (G s) allow b k [] t := by
  classical
  simp only [view, PMF.bind_apply]
  rw [tsum_eq_single s]
  · simp [PMF.map_apply]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

private theorem rrv_view_dom {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (v : S × List Y) :
    view seed G allow b k v ≤ ENNReal.ofReal (Real.exp (schedule (G v.1) v.2).sum) *
      view seed G allow (!b) k v := by
  rcases v with ⟨s,t⟩
  rw [rrv_view_mass, rrv_view_mass]
  have h := rrv_run_dom (G s) allow b k [] t
  simp only [schedule, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, sub_zero] at h
  calc
    _ ≤ _ := mul_le_mul_right (a := seed s) h
    _ = _ := by ac_rfl

private theorem stopped_pure_path_bound {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) {v : S × List Y}
    (hv : v ∈ (view seed G allow b k).support) :
    (view seed G allow (!b) k) v ≠ 0 ∧
      |Real.log (((view seed G allow b k) v).toReal / ((view seed G allow (!b) k) v).toReal)| ≤
      (schedule (G v.1) v.2).sum := by
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let c := (schedule (G v.1) v.2).sum
  have h₁ : p v ≤ ENNReal.ofReal (Real.exp c) * q v := rrv_view_dom seed G allow b k v
  have h₂ : q v ≤ ENNReal.ofReal (Real.exp c) * p v := by
    simpa [p, q, c] using rrv_view_dom seed G allow (!b) k v
  have hp : p v ≠ 0 := (PMF.mem_support_iff _ _).mp hv
  have hq : q v ≠ 0 := fun h => hp (by simpa [h] using h₁)
  refine ⟨hq, ?_⟩
  have hp' := ENNReal.toReal_pos hp (p.apply_ne_top v)
  have hq' := ENNReal.toReal_pos hq (q.apply_ne_top v)
  have log_le {a d : PMF (S × List Y)} (hm : a v ≤ ENNReal.ofReal (Real.exp c) * d v)
      (ha : 0 < (a v).toReal) (hd : 0 < (d v).toReal) :
      Real.log ((a v).toReal / (d v).toReal) ≤ c := by
    apply (Real.log_le_iff_le_exp (div_pos ha hd)).mpr
    apply (div_le_iff₀ hd).mpr
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.apply_ne_top v)) hm
  change |Real.log ((p v).toReal / (q v).toReal)| ≤ c
  apply abs_le.mpr
  constructor
  · have h := log_le h₂ hq' hp'
    rw [Real.log_div hq'.ne' hp'.ne'] at h
    rw [Real.log_div hp'.ne' hq'.ne']
    linarith
  · exact log_le h₁ hp' hq'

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

theorem solution (k : ℕ) (E δ : ℝ) (hE : 0 < E) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) : IsFilter k E δ (filterAllows E δ) := by
  classical
  intro S Y seed G b
  let allow := filterAllows E δ
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let es (v : S × List Y) := schedule (G v.1) v.2
  let V (v : S × List Y) := energy (es v)
  let A := centeredLoss p q G b
  let ℓ := Real.log (1 / δ)
  let x := E ^ 2 / (28.04 * ℓ)
  have hδone : δ < 1 := hδ'.trans (by
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    rw [one_mul]
    exact Real.one_lt_exp_iff.mpr zero_lt_one)
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div hδ).mpr hδone)
  have hx : 0 < x := by dsimp [x]; positivity
  have hm := stopped_canonical_moment seed G allow b k
  have ht := rrv_positive_energy_tail p A V (fun v => rrv_energy_nonneg (es v))
    hm δ x hδ hδ'.le hx
  change p.toOuterMeasure {v | (E : WithTop ℝ) < absLoss p q v} ≤ ENNReal.ofReal δ
  refine (p.toOuterMeasure_mono ?_).trans ht
  rintro v ⟨hbad, hv⟩
  obtain ⟨hq, hpath⟩ := stopped_pure_path_bound seed G allow b k hv
  have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
  change q v ≠ 0 at hq
  change |Real.log ((p v).toReal / (q v).toReal)| ≤ (es v).sum at hpath
  change (E : WithTop ℝ) < absLoss p q v at hbad
  have hlarge : E < |Real.log ((p v).toReal / (q v).toReal)| := by
    simpa [absLoss, hp, hq] using hbad
  have hpos : 0 < V v := by
    by_contra! hn
    have hz : V v = 0 := le_antisymm hn (rrv_energy_nonneg (es v))
    rw [rrv_sum_eq_zero_of_energy_zero (es v) hz] at hpath
    linarith
  have hallowed : allow (es v) := by
    rcases rrv_stopped_allowed seed G allow b k hv with hnil | ha
    · have hz : V v = 0 := by simp [V, es, hnil, schedule, energy]
      exact False.elim ((ne_of_gt hpos) hz)
    · exact ha
  change drift (es v) + radius (V v) x ℓ ≤ E at hallowed
  obtain ⟨hc₀, hc⟩ := rrv_compensator_bounds (G v.1) b v.2
  have hsplit : Real.log ((p v).toReal / (q v).toReal) =
      A v + stoppedCompensator (G v.1) b v.2 := by
    simp [A, centeredLoss]
  have htri := abs_add_le (A v) (stoppedCompensator (G v.1) b v.2)
  rw [← hsplit, abs_of_nonneg hc₀] at htri
  change stoppedCompensator (G v.1) b v.2 ≤ drift (es v) at hc
  exact ⟨hpos, by change radius (V v) x ℓ ≤ |A v|; linarith⟩
