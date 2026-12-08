-- Prove2me | solution 2 for RRV16.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:02:08.509304+00:00
-- url     : https://prove2.me/submissions/dae7fe4e-a664-40d9-a35d-d73cebf1a717

import Theorems.hex_6c.hex_a0.Thm_RRV16_stopped_canonical_moment

open RRV16 MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem rrv_kl_upper {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) :
    (∑' y, ((G.law b h) y).toReal *
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal)) ≤
      G.eps h * (Real.exp (G.eps h) - 1) / 2 := by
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
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((G.law (!c) h).apply_ne_top y)) (G.pure_dp c h y)
  have pair (y : Y) : (p y).toReal ≤ Real.exp e * (q y).toReal ∧
      (q y).toReal ≤ Real.exp e * (p y).toReal := ⟨dom b y, by simpa [p, q] using dom (!b) y⟩
  have qpos (y : Y) (hp : 0 < (p y).toReal) : 0 < (q y).toReal := by
    by_contra! hn
    have d := (pair y).1
    rw [le_antisymm hn ENNReal.toReal_nonneg, mul_zero] at d
    linarith
  have bounded (y : Y) : L y ∈ Set.Icc (-e) e := by
    obtain ⟨hpq,hqp⟩ := pair y
    by_cases hp : (p y).toReal = 0
    · simpa [L, hp] using (show 0 ∈ Set.Icc (-e) e from ⟨by linarith, he⟩)
    have hp' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hq' := qpos y hp'
    have t₁ := (Real.log_le_iff_le_exp (div_pos hp' hq')).2 ((div_le_iff₀ hq').2 hpq)
    have t₂ := (Real.log_le_iff_le_exp (div_pos hq' hp')).2 ((div_le_iff₀ hp').2 hqp)
    change -e ≤ Real.log ((p y).toReal / (q y).toReal) ∧ _
    constructor
    · rw [Real.log_div hp'.ne' hq'.ne']
      rw [Real.log_div hq'.ne' hp'.ne'] at t₂
      linarith
    · exact t₁
  let m := ∫ y, L y ∂p.toMeasure
  have hI : Integrable L p.toMeasure :=
    Integrable.of_mem_Icc (-e) e Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall bounded)
  have meanEq : m = ∑' y, (p y).toReal * L y := by
    simpa [m,smul_eq_mul] using PMF.integral_eq_tsum p L hI
  have g := hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall bounded)
  let f := fun y => Real.exp (-1 * (L y - m))
  have gi : Integrable f p.toMeasure := g.integrable_exp_mul (-1)
  have gu : (∫ y, f y ∂p.toMeasure) ≤ Real.exp (e^2/2) := by
    have v := g.mgf_le (-1)
    simp only [mgf, sub_neg_eq_add, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg he he), NNReal.coe_ofNat] at v
    convert v using 1
    congr 1
    ring
  have atom (y : Y) : (p y).toReal * f y = (q y).toReal * Real.exp m := by
    by_cases hz : (p y).toReal = 0
    · have z := (pair y).2
      rw [hz, mul_zero] at z
      simp [hz, le_antisymm z ENNReal.toReal_nonneg]
    have hp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have hq := qpos y hp
    dsimp only [f]
    rw [show -1 * (L y - m) = m - L y by ring, Real.exp_sub]
    simp only [L, Real.exp_log (div_pos hp hq)]
    field_simp
  have integralEq : (∫ y, f y ∂p.toMeasure) = Real.exp m := by
    rw [PMF.integral_eq_tsum p f gi]
    simp only [smul_eq_mul, atom, tsum_mul_right, ← ENNReal.tsum_toReal_eq q.apply_ne_top,
      q.tsum_coe, ENNReal.toReal_one, one_mul]
  rw [integralEq] at gu
  have hm := Real.exp_le_exp.mp gu
  change (∑' y, (p y).toReal * L y) ≤ e * (Real.exp e - 1) / 2
  rw [← meanEq]
  have hlinear := Real.add_one_le_exp e
  nlinarith [mul_nonneg he (show 0 ≤ Real.exp e - 1 - e by linarith)]

private theorem rrv_gauss_mix (a b β : ℝ) (hβ : 0 < β) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
      ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2))) =
      ENNReal.ofReal (Real.sqrt (β / (b^2+β)) * Real.exp (a^2/(2*(b^2+β)))) := by
  let s := b^2 + β
  have hs : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg b) hβ
  let c := Real.sqrt (β / (2 * Real.pi)) * Real.exp (a^2/(2*s))
  let g (x : ℝ) := Real.exp (-(s/2)*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (half_pos hs)
  have hcg : Integrable (fun t : ℝ => c * g (t-a/s)) := (hg.comp_sub_right (a/s)).const_mul c
  have cn : 0 ≤ c := by dsimp [c]; positivity
  have hpos : 0 ≤ᵐ[volume] (fun t : ℝ => c * g (t-a/s)) :=
    Filter.Eventually.of_forall (fun t => mul_nonneg cn (Real.exp_pos _).le)
  have hcombine (t : ℝ) : ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
      ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2)) = ENNReal.ofReal (c * g (t-a/s)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold c g
    congr 1
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hs.ne']
    dsimp [s]
    ring
  simp_rw [hcombine]
  rw [← ofReal_integral_eq_lintegral_ofReal hcg hpos, integral_const_mul,
    integral_sub_right_eq_self g (a/s)]
  change ENNReal.ofReal (c * (∫ t : ℝ, Real.exp (-(s/2)*t^2))) = _
  rw [integral_gaussian]
  have hroot : Real.sqrt (β/(2*Real.pi)) * Real.sqrt (Real.pi / (s/2)) =
      Real.sqrt (β/s) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hs.ne', Real.pi_ne_zero]
  unfold c
  rw [mul_right_comm, hroot]

private theorem rrv_mixture_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (β : ℝ) (hβ : 0 < β)
    (hmix : ∀ a b : ℝ,
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
        ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2))) =
        ENNReal.ofReal (Real.sqrt (β / (b^2+β)) * Real.exp (a^2/(2*(b^2+β))))) :
    (∫⁻ ω, ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
      Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β)))) ∂μ) ≤ 1 := by
  let ρ (t : ℝ) := ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2))
  let F (t : ℝ) (ω : Ω) := Real.exp (t * A ω - t ^ 2 / 2 * B ω ^ 2)
  have hnorm : (∫⁻ t : ℝ, ρ t) = 1 := by simpa [ρ, hβ.ne'] using hmix 0 0
  have hbound (t : ℝ) : (∫⁻ ω, ENNReal.ofReal (F t ω) ∂μ) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint t)
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hcanonical t)
  have hmeas : Measurable (fun z : Ω × ℝ => ρ z.2 * ENNReal.ofReal (F z.2 z.1)) := by
    unfold ρ F
    fun_prop
  calc
    _ = ∫⁻ ω, ∫⁻ t : ℝ, ρ t * ENNReal.ofReal (F t ω) ∂volume ∂μ := by
      apply lintegral_congr
      intro ω
      exact (hmix (A ω) (B ω)).symm
    _ = ∫⁻ t : ℝ, ∫⁻ ω, ρ t * ENNReal.ofReal (F t ω) ∂μ := by
      apply lintegral_lintegral_swap
      exact hmeas.aemeasurable
    _ ≤ ∫⁻ t : ℝ, ρ t := by
      apply lintegral_mono
      intro t
      change (∫⁻ ω, ρ t * ENNReal.ofReal (F t ω) ∂μ) ≤ ρ t
      have hf : Measurable (fun ω => ENNReal.ofReal (F t ω)) := by unfold F; fun_prop
      rw [lintegral_const_mul (ρ t) hf]
      exact (mul_le_mul_right (hbound t) (ρ t)).trans_eq (mul_one _)
    _ = 1 := hnorm

private theorem rrv_tail_implies_large_mix (a b δ β : ℝ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β)
    (h : Real.sqrt ((b ^ 2 + β) * (2 + Real.log (b ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |a|) :
    1 / δ ≤ Real.sqrt (β / (b ^ 2 + β)) * Real.exp (a ^ 2 / (2 * (b ^ 2 + β))) := by
  let d := b ^ 2 + β
  let r := b ^ 2 / β + 1
  let ℓ := Real.log (1 / δ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [div_nonneg (sq_nonneg b) hβ.le]
  have hlog := Real.log_nonneg hr
  have hℓ : 1 ≤ ℓ := by
    apply (Real.le_log_iff_exp_le (div_pos zero_lt_one hδ)).mpr
    apply (le_div_iff₀ hδ).mpr
    linarith [(le_div_iff₀ (Real.exp_pos 1)).mp hδmax]
  have hsq := (Real.sqrt_le_iff.mp h).2
  rw [sq_abs] at hsq
  have hratio : (2 + Real.log r) * ℓ ≤ a ^ 2 / d :=
    (le_div_iff₀ hd).mpr (by change d * (2 + Real.log r) * ℓ ≤ a ^ 2 at hsq; linarith only [hsq])
  have hneglog : Real.log (β / d) = -Real.log r := by
    rw [← Real.log_inv]
    congr 1
    dsimp [r, d]
    rw [inv_eq_one_div]
    field_simp
  change 1 / δ ≤ Real.sqrt (β / d) * Real.exp (a ^ 2 / (2 * d))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (Real.sqrt_pos.2 (div_pos hβ hd)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (div_pos hβ hd).le, Real.log_exp, hneglog]
  change ℓ ≤ -Real.log r / 2 + a ^ 2 / (2 * d)
  rw [show a ^ 2 / (2 * d) = (a ^ 2 / d) / 2 by rw [div_div, mul_comm d]]
  nlinarith [mul_nonneg hlog (sub_nonneg.mpr hℓ)]

private theorem rrv_mix_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (δ β : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β)
    (hmix : (∫⁻ ω, ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
      Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β)))) ∂μ) ≤ 1) :
    μ.real {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ δ := by
  let Z (ω : Ω) := ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
    Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β))))
  have hm : Measurable Z := by dsimp [Z]; fun_prop
  have hd' : 0 < 1 / δ := by positivity
  have hmkv := meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hd').ne' ENNReal.ofReal_ne_top
  have hbound : μ {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ μ {ω | ENNReal.ofReal (1 / δ) ≤ Z ω} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (rrv_tail_implies_large_mix _ _ _ _ hδ hδmax hβ hω)
      _ ≤ _ := hmkv
      _ ≤ 1 / ENNReal.ofReal (1 / δ) := by
        change (∫⁻ ω, Z ω ∂μ) / _ ≤ _
        gcongr
      _ = _ := by rw [ENNReal.ofReal_div_of_pos hδ, ENNReal.ofReal_one]; simp
  simpa [measureReal_def, ENNReal.toReal_ofReal hδ.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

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
    · exact rrv_kl_upper G b _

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
  let B (v : T) := Real.sqrt (V v)
  let F (u : ℝ) (v : T) := Real.exp (u * A v - u ^ 2 / 2 * B v ^ 2)
  have hlin (u : ℝ) : (∫⁻ v, ENNReal.ofReal (F u v) ∂p.toMeasure) ≤ 1 := by
    rw [rrv_pmf_lintegral]
    simpa only [F, B, Real.sq_sqrt (hV _)] using hm u
  have hnonneg (u : ℝ) : 0 ≤ᵐ[p.toMeasure] F u :=
    Filter.Eventually.of_forall (fun v => (Real.exp_pos _).le)
  have hint (u : ℝ) : Integrable (F u) p.toMeasure :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnonneg u)).2 ((hlin u).trans_lt (by simp))⟩
  have hcanon (u : ℝ) : (∫ v, F u v ∂p.toMeasure) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hint u) (hnonneg u), ENNReal.ofReal_one]
    exact hlin u
  have hmixed := rrv_mixture_expectation p.toMeasure A B Measurable.of_discrete
    Measurable.of_discrete hint hcanon x hx (fun a b => rrv_gauss_mix a b x hx)
  have ht := rrv_mix_tail p.toMeasure A B Measurable.of_discrete Measurable.of_discrete
    δ x hd hd' hx hmixed
  apply le_trans (p.toOuterMeasure_apply_le_toMeasure_apply _)
  apply le_trans (measure_mono (t := {v | Real.sqrt ((B v ^ 2 + x) *
      (2 + Real.log (B v ^ 2 / x + 1)) * Real.log (1 / δ)) ≤ |A v|}) ?_)
  · simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal ht
  · intro v hv
    rcases hv with ⟨_, hr⟩
    simpa [B, Real.sq_sqrt (hV v), RRV16.radius, add_comm (1 : ℝ) (V v / x)] using hr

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
