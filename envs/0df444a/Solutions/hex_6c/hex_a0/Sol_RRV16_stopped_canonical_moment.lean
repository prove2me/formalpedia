-- Prove2me | solution 1 for RRV16.stopped_canonical_moment
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T18:51:26.417468+00:00
-- url     : https://prove2.me/submissions/c48905c5-5893-4e81-8207-6cce7a30413c

import Definitions.hex_8f.hex_a2.Def_RRV16_StoppedLoss
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

open RRV16 MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem rrv_step_lintegral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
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

private theorem rrv_step_moment {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) (u : ℝ) :
    let p := G.law b h
    let q := G.law (!b) h
    let L := fun y : Y => Real.log ((p y).toReal / (q y).toReal)
    let m := max 0 (∑' y, (p y).toReal * L y)
    (∑' y, p y * ENNReal.ofReal (Real.exp (u * (L y - m) - u ^ 2 / 2 * G.eps h ^ 2))) ≤ 1 := by
  classical
  let : MeasurableSpace Y := ⊤
  let p := G.law b h
  let q := G.law (!b) h
  let L := fun y : Y => Real.log ((p y).toReal / (q y).toReal)
  let e := G.eps h
  have he : 0 ≤ e := G.eps_nonneg h
  have dom (c : Bool) (y : Y) : ((G.law c h) y).toReal ≤
      Real.exp e * ((G.law (!c) h) y).toReal := by
    simpa [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((G.law (!c) h).apply_ne_top y)) (G.pure_dp c h y)
  have ratios (y : Y) : (p y).toReal ≤ Real.exp e * (q y).toReal ∧
      (q y).toReal ≤ Real.exp e * (p y).toReal := ⟨dom b y, by simpa [p, q] using dom (!b) y⟩
  have bounded (y : Y) : L y ∈ Set.Icc (-e) e := by
    obtain ⟨hpq,hqp⟩ := ratios y
    by_cases hp : (p y).toReal = 0
    · simpa [L, hp] using (show 0 ∈ Set.Icc (-e) e from ⟨by linarith, he⟩)
    have hp' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hq' : 0 < (q y).toReal := by
      by_contra! hn
      have hz := le_antisymm hn ENNReal.toReal_nonneg
      rw [hz, mul_zero] at hpq
      linarith
    have t₁ := (Real.log_le_iff_le_exp (div_pos hp' hq')).2 ((div_le_iff₀ hq').2 hpq)
    have t₂ := (Real.log_le_iff_le_exp (div_pos hq' hp')).2 ((div_le_iff₀ hp').2 hqp)
    change -e ≤ Real.log ((p y).toReal / (q y).toReal) ∧ _ 
    constructor
    · rw [Real.log_div hp'.ne' hq'.ne']
      rw [Real.log_div hq'.ne' hp'.ne'] at t₂
      linarith
    · exact t₁
  have pSum (r : PMF Y) : (∑' y, (r y).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq r.apply_ne_top, r.tsum_coe, ENNReal.toReal_one]
  have summ (r : PMF Y) : Summable (fun y => (r y).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe_ne_top r)
  have hsumL : Summable (fun y => (p y).toReal * L y) := by
    apply Summable.of_norm_bounded ((summ p).mul_right e)
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (bounded y)) ENNReal.toReal_nonneg
  have hKL : 0 ≤ ∑' y, (p y).toReal * L y := by
    have lo (y : Y) : (p y).toReal - (q y).toReal ≤ (p y).toReal * L y := by
      by_cases hp : (p y).toReal = 0
      · simp [hp]
      have hp' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hq' : 0 < (q y).toReal := by
        by_contra! hn
        have d := (ratios y).1
        rw [le_antisymm hn ENNReal.toReal_nonneg, mul_zero] at d
        linarith
      have g := Real.one_sub_inv_le_log_of_pos (div_pos hp' hq')
      change _ ≤ (p y).toReal * Real.log _
      calc
        _ = (p y).toReal * (1 - ((p y).toReal / (q y).toReal)⁻¹) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left g hp'.le
    have z := ((summ p).sub (summ q)).tsum_le_tsum lo hsumL
    simpa [Summable.tsum_sub (summ p) (summ q), pSum] using z
  have hI : Integrable L p.toMeasure :=
    Integrable.of_mem_Icc (-e) e Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall bounded)
  have meanEq : (∫ y, L y ∂p.toMeasure) = ∑' y, (p y).toReal * L y := by
    simpa [smul_eq_mul] using PMF.integral_eq_tsum p L hI
  have g := hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall bounded)
  let μ := ∫ y, L y ∂p.toMeasure
  let f := fun y => Real.exp (u * (L y - μ))
  let d := Real.exp (u ^ 2 / 2 * e ^ 2)
  have hd : 0 < d := Real.exp_pos _
  have gi := g.integrable_exp_mul u
  have gu : (∫ y, f y ∂p.toMeasure) ≤ d := by
    have v := g.mgf_le u
    simp only [mgf, sub_neg_eq_add, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg he he), NNReal.coe_ofNat] at v
    change _ ≤ Real.exp (u ^ 2 / 2 * e ^ 2)
    convert v using 1
    congr 1
    ring
  have fi : Integrable (fun y => f y / d) p.toMeasure := gi.div_const _
  have fm : (∫ y, f y / d ∂p.toMeasure) ≤ 1 := by
    rw [integral_div]
    exact (div_le_one hd).mpr gu
  change (∑' y, p y * ENNReal.ofReal (Real.exp (u * (L y - max 0 (∑' z, (p z).toReal * L z)) -
      u ^ 2 / 2 * e ^ 2))) ≤ 1
  rw [max_eq_right hKL, ← meanEq]
  simp only [Real.exp_sub]
  change (∑' y, p y * ENNReal.ofReal (f y / d)) ≤ 1
  have hn : 0 ≤ᵐ[p.toMeasure] (fun y => f y / d) :=
    Filter.Eventually.of_forall (fun y => (div_pos (Real.exp_pos _) hd).le)
  rw [← rrv_step_lintegral, ← ofReal_integral_eq_lintegral_ofReal fi hn, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal fm

private noncomputable def rrv_scoreFrom {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) : List Y → ℝ
  | [] => 0
  | y :: t => Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) +
      rrv_scoreFrom G b (h ++ [y]) t

private noncomputable def rrv_pathScore {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) : ℝ := rrv_scoreFrom G b [] h

private theorem rrv_pathScore_nil {Y : Type} (G : PureGame Y) (b : Bool) :
    rrv_pathScore G b [] = 0 := rfl

private theorem rrv_from_snoc {Y : Type} (G : PureGame Y) (b : Bool)
    (h t : List Y) (y : Y) :
    rrv_scoreFrom G b h (t ++ [y]) = rrv_scoreFrom G b h t +
      Real.log (((G.law b (h ++ t)) y).toReal / ((G.law (!b) (h ++ t)) y).toReal) := by
  induction t generalizing h with
  | nil => simp [rrv_scoreFrom]
  | cons a t ih =>
    simp only [List.cons_append, rrv_scoreFrom, ih, List.append_assoc, List.nil_append,
      add_assoc]

private theorem rrv_pathScore_snoc {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) (y : Y) :
    rrv_pathScore G b (h ++ [y]) = rrv_pathScore G b h +
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) := by
  simpa [rrv_pathScore] using rrv_from_snoc G b [] h y

private theorem rrv_law_change {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) (y : Y) :
    G.law b h y = ENNReal.ofReal (Real.exp
      (Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal))) * G.law (!b) h y := by
  by_cases hq : G.law (!b) h y = 0
  · have hp : G.law b h y = 0 := by simpa [hq] using G.pure_dp b h y
    simp [hp, hq]
  · have hp : G.law b h y ≠ 0 := by
      intro hp
      apply hq
      simpa [hp] using G.pure_dp (!b) h y
    have hp' := ENNReal.toReal_pos hp ((G.law b h).apply_ne_top y)
    have hq' := ENNReal.toReal_pos hq ((G.law (!b) h).apply_ne_top y)
    rw [Real.exp_log (div_pos hp' hq')]
    apply (ENNReal.toReal_eq_toReal_iff' ((G.law b h).apply_ne_top y)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((G.law (!b) h).apply_ne_top y))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hp' hq').le, div_mul_cancel₀ _ hq'.ne']

private theorem rrv_run_change {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) :
    run G allow b k h t = ENNReal.ofReal (Real.exp
      (rrv_pathScore G b t - rrv_pathScore G b h)) * run G allow (!b) k h t := by
  classical
  have hbase (h : List Y) : PMF.pure h t = ENNReal.ofReal (Real.exp
      (rrv_pathScore G b t - rrv_pathScore G b h)) * PMF.pure h t := by
    by_cases ht : t = h <;> simp [ht]
  induction k generalizing h with
  | zero => exact hbase h
  | succ k ih =>
    simp only [run]
    split
    · simp only [PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      have hstep := rrv_law_change G b h y
      have htail := ih (h ++ [y])
      calc
        _ = _ := congrArg₂ (· * ·) hstep htail
        _ = _ := by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            rrv_pathScore_snoc]
          congr 3
          ring
    · exact hbase h

private theorem rrv_view_log_score {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (v : S × List Y)
    (hv : v ∈ (view seed G allow b k).support) :
    Real.log (((view seed G allow b k) v).toReal / ((view seed G allow (!b) k) v).toReal) =
      rrv_pathScore (G v.1) b v.2 := by
  classical
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let L := rrv_pathScore (G v.1) b v.2
  have hm (c : Bool) : view seed G allow c k v = seed v.1 * run (G v.1) allow c k [] v.2 := by
    rcases v with ⟨s,t⟩
    simp only [view, PMF.bind_apply]
    rw [tsum_eq_single s]
    · simp [PMF.map_apply]
    · intro a ha
      simp [PMF.map_apply, Ne.symm ha]
  have hpq : p v = ENNReal.ofReal (Real.exp L) * q v := by
    dsimp only [p, q, L]
    rw [hm, hm, rrv_run_change (G v.1) allow b k [] v.2,
      rrv_pathScore_nil, sub_zero]
    ac_rfl
  have hp : p v ≠ 0 := (PMF.mem_support_iff _ _).mp hv
  have hq : q v ≠ 0 := fun z => hp (by simp [hpq, z])
  have hq' := ENNReal.toReal_pos hq (q.apply_ne_top v)
  change Real.log ((p v).toReal / (q v).toReal) = L
  rw [hpq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    mul_div_cancel_right₀ _ hq'.ne', Real.log_exp]

private theorem rrv_moment_bind {α β : Type} (p : PMF α) (q : α → PMF β)
    (f : β → ℝ≥0∞) :
    (∑' b, p.bind q b * f b) = ∑' a, p a * (∑' b, q a b * f b) := by
  simpa only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right,
    mul_assoc] using
      (ENNReal.tsum_comm (f := fun b a => p a * (q a b * f b)))

private theorem rrv_moment_pure {α : Type} (a : α) (f : α → ℝ≥0∞) :
    (∑' b, PMF.pure a b * f b) = f a := by
  classical
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

private theorem rrv_moment_run {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h : List Y) (W : List Y → ℝ≥0∞)
    (hstep : ∀ t, (∑' y, G.law b t y * W (t ++ [y])) ≤ W t) :
    (∑' t, run G allow b k h t * W t) ≤ W h := by
  classical
  induction k generalizing h with
  | zero => exact (rrv_moment_pure h W).le
  | succ k ih =>
    simp only [run]
    split
    · rw [rrv_moment_bind]
      exact (ENNReal.tsum_le_tsum (fun y => mul_le_mul_right (ih (h ++ [y])) _)).trans (hstep h)
    · exact (rrv_moment_pure h W).le

private theorem rrv_moment_view_le_one {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (W : S → List Y → ℝ≥0∞)
    (hstep : ∀ s h, (∑' y, (G s).law b h y * W s (h ++ [y])) ≤ W s h)
    (hinit : ∀ s, W s [] = 1) :
    (∑' v : S × List Y, view seed G allow b k v * W v.1 v.2) ≤ 1 := by
  unfold view
  rw [rrv_moment_bind]
  calc
    _ ≤ ∑' s, seed s * W s [] := by
      apply ENNReal.tsum_le_tsum
      intro s
      apply mul_le_mul_right
      simp only [PMF.map, rrv_moment_bind, Function.comp_apply, rrv_moment_pure]
      exact rrv_moment_run (G s) allow b k [] (W s) (hstep s)
    _ = 1 := by simp [hinit]

private theorem rrv_history_map_snoc {Y α : Type} (f : List Y → α) (h : List Y) (y : Y) :
    (List.range (h ++ [y]).length).map (fun i => f ((h ++ [y]).take i)) =
    (List.range h.length).map (fun i => f (h.take i)) ++ [f h] := by
  rw [List.length_append]
  simp only [List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
    List.take_append_of_le_length (le_refl h.length), List.take_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

private noncomputable def rrv_stepDrift {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) : ℝ :=
  max 0 (∑' y, ((G.law b h) y).toReal *
    Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal))

private theorem rrv_comp_snoc {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) (y : Y) :
    stoppedCompensator G b (h ++ [y]) = stoppedCompensator G b h + rrv_stepDrift G b h := by
  change ((List.range (h ++ [y]).length).map (fun i => rrv_stepDrift G b ((h ++ [y]).take i))).sum = _
  rw [rrv_history_map_snoc, List.sum_append, List.sum_singleton]
  rfl

private theorem rrv_energy_snoc {Y : Type} (G : PureGame Y) (h : List Y) (y : Y) :
    energy (schedule G (h ++ [y])) = energy (schedule G h) + (G.eps h)^2 := by
  unfold energy schedule
  rw [rrv_history_map_snoc, List.map_append, List.sum_append]
  simp

private noncomputable def rrv_weight {Y : Type} (G : PureGame Y) (b : Bool) (u : ℝ)
    (score : List Y → ℝ) (h : List Y) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u * (score h - stoppedCompensator G b h) -
    u ^ 2 / 2 * energy (schedule G h)))

private theorem rrv_weight_step {Y : Type} (G : PureGame Y) (b : Bool) (u : ℝ)
    (score : List Y → ℝ) (h : List Y)
    (hscore : ∀ y, score (h ++ [y]) = score h +
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal))
    (hm : (∑' y, (G.law b h) y * ENNReal.ofReal (Real.exp
      (u * (Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) -
        rrv_stepDrift G b h) - u ^ 2 / 2 * (G.eps h)^2))) ≤ 1) :
    (∑' y, (G.law b h) y * rrv_weight G b u score (h ++ [y])) ≤ rrv_weight G b u score h := by
  let F (y : Y) := ENNReal.ofReal (Real.exp
    (u * (Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) -
      rrv_stepDrift G b h) - u ^ 2 / 2 * (G.eps h)^2))
  have splitWeight (y : Y) : rrv_weight G b u score (h ++ [y]) =
      F y * rrv_weight G b u score h := by
    unfold rrv_weight F
    rw [rrv_energy_snoc, rrv_comp_snoc, hscore,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  calc
    _ = (∑' y, (G.law b h) y * F y) * rrv_weight G b u score h := by
      simp_rw [splitWeight, ← mul_assoc, ENNReal.tsum_mul_right]
    _ ≤ 1 * rrv_weight G b u score h := by gcongr
    _ = _ := one_mul _

theorem solution {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (u : ℝ) :
    let p := view seed G allow b k
    let q := view seed G allow (!b) k
    (∑' v : S × List Y, p v * ENNReal.ofReal (Real.exp
      (u * centeredLoss p q G b v - u ^ 2 / 2 * energy (schedule (G v.1) v.2)))) ≤ 1 := by
  classical
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let W (s : S) := rrv_weight (G s) b u (rrv_pathScore (G s) b)
  have step (s : S) (h : List Y) :
      (∑' y, (G s).law b h y * W s (h ++ [y])) ≤ W s h :=
    rrv_weight_step (G s) b u _ h (rrv_pathScore_snoc (G s) b h)
      (rrv_step_moment (G s) b h u)
  have start (s : S) : W s [] = 1 := by
    simp [W, rrv_weight, rrv_pathScore_nil, stoppedCompensator, energy, schedule]
  refine le_trans (le_of_eq ?_) (rrv_moment_view_le_one seed G allow b k W step start)
  apply tsum_congr
  intro v
  by_cases hv : v ∈ p.support
  · have hlog := rrv_view_log_score seed G allow b k v hv
    change p v * ENNReal.ofReal (Real.exp (u * (Real.log ((p v).toReal / (q v).toReal) -
      stoppedCompensator (G v.1) b v.2) - u ^ 2 / 2 * energy (schedule (G v.1) v.2))) = _
    change Real.log ((p v).toReal / (q v).toReal) = _ at hlog
    rw [hlog]
    rfl
  · have hz := (p.apply_eq_zero_iff v).mpr hv
    change p v * _ = p v * _
    simp [hz]
