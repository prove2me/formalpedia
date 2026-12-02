-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:11:52.445528+00:00
-- url     : https://prove2.me/submissions/27726b32-3f7a-4817-affb-05a92994faf3

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-! ### The initial law has mass at most one -/

theorem rho_nonneg (I : Instance U K) (u : Fin U) : 0 ≤ I.rho u := by
  have h1 := I.lam_nonneg u
  have h2 := I.lam_le_one u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  apply div_nonneg
  · exact mul_nonneg h1 (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

theorem rho_le_one (I : Instance U K) (u : Fin U) : I.rho u ≤ 1 := by
  have h1 := I.lam_nonneg u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  have hpos : 0 < (1 - I.lam u) * I.mu u (I.kstar u) := mul_pos (by linarith) (by linarith)
  rw [div_le_one hpos]
  nlinarith

theorem geom_partial (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - r) * r ^ n = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem initLaw_univ_le (I : Instance U K) : I.initLaw Set.univ ≤ 1 := by
  classical
  rw [Instance.initLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N : ℕ := F.sup (fun q => Finset.univ.sup q) + 1
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin U => Finset.range N) := by
    intro q hq
    rw [Fintype.mem_piFinset]
    intro u
    rw [Finset.mem_range]
    have h1 : q u ≤ Finset.univ.sup q := Finset.le_sup (f := q) (Finset.mem_univ u)
    have h2 : Finset.univ.sup q ≤ F.sup (fun q => Finset.univ.sup q) :=
      Finset.le_sup (f := fun q => Finset.univ.sup q) hq
    omega
  have hnn : ∀ q : Fin U → ℕ, 0 ≤ ∏ u, (1 - I.rho u) * I.rho u ^ q u := by
    intro q
    exact Finset.prod_nonneg fun u _ =>
      mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
  calc ∑ q ∈ F, ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u)
      ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ∏ u, (1 - I.rho u) * I.rho u ^ q u) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q)]
    _ = ENNReal.ofReal (∏ u : Fin U, ∑ n ∈ Finset.range N, (1 - I.rho u) * I.rho u ^ n) := by
        rw [Finset.prod_univ_sum]
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_one
        · intro u _
          exact Finset.sum_nonneg fun n _ =>
            mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
        · intro u _
          rw [geom_partial]
          linarith [pow_nonneg (rho_nonneg I u) N]
    _ = 1 := ENNReal.ofReal_one

/-! ### The seed measure -/

theorem uniformFin_univ (hK : 1 ≤ K) : uniformFin K Set.univ = 1 := by
  simp only [uniformFin, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : K ≠ 0)) (ENNReal.natCast_ne_top K)

instance uniformFin_prob (K : ℕ) [NeZero K] : IsProbabilityMeasure (uniformFin K) :=
  ⟨uniformFin_univ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne K))⟩

instance seedLaw_prob [NeZero K] : IsProbabilityMeasure (seedLaw U K) := by
  unfold seedLaw; infer_instance

/-- The law of the whole seed sequence. -/
noncomputable abbrev μs (U K : ℕ) : Measure (ℕ → Seed U K) :=
  Measure.infinitePi fun _ : ℕ => seedLaw U K

/-- An event that only depends on the seeds has `I.P`-probability at most its seed probability. -/
theorem P_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P {ω : Ω U K | ω.2 ∈ T} ≤ μs U K T := by
  have hset : {ω : Ω U K | ω.2 ∈ T} = Set.univ ×ˢ T := by ext ω; simp
  rw [hset, Instance.P, Measure.prod_prod]
  calc I.initLaw Set.univ * μs U K T ≤ 1 * μs U K T := by
        gcongr; exact initLaw_univ_le I
    _ = μs U K T := one_mul _

instance P_finite [NeZero K] (I : Instance U K) : IsFiniteMeasure I.P := by
  constructor
  rw [Instance.P, ← Set.univ_prod_univ, Measure.prod_prod]
  calc I.initLaw Set.univ * (Measure.infinitePi fun _ : ℕ => seedLaw U K) Set.univ
      ≤ 1 * 1 := by
        gcongr
        · exact initLaw_univ_le I
        · exact prob_le_one
    _ < ⊤ := by simp

theorem P_real_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P.real {ω : Ω U K | ω.2 ∈ T} ≤ (μs U K).real T := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (P_le_seed I T)

/-! ### Bernoulli coordinates of one seed -/

/-- The arrival indicator of queue `u` read from one seed. -/
noncomputable def aS (I : Instance U K) (u : Fin U) (s : Seed U K) : ℝ :=
  if ((s.1 u : unitInterval) : ℝ) ≤ I.lam u then 1 else 0

/-- The service indicator of link `(u, k)` read from one seed. -/
noncomputable def rS (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) : ℝ :=
  if ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k then 1 else 0

theorem A_eq (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K) :
    (I.A u l ω : ℝ) = aS I u (ω.2 l) := by
  unfold Instance.A aS; split_ifs <;> simp

theorem R_eq (I : Instance U K) (u : Fin U) (k : Fin K) (l : ℕ) (ω : Ω U K) :
    (I.R u k l ω : ℝ) = rS I u k (ω.2 l) := by
  unfold Instance.R rS; split_ifs <;> simp

theorem meas_aS (I : Instance U K) (u : Fin U) : Measurable (aS I u) := by
  unfold aS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
    measurable_const

theorem meas_rS (I : Instance U K) (u : Fin U) (k : Fin K) : Measurable (rS I u k) := by
  unfold rS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp
    ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const

theorem volume_le (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) ≤ p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) ≤ p} = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Icc, sub_zero]

theorem pi_coord {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (S : Set unitInterval) :
    (Measure.pi fun _ : ι => (volume : Measure unitInterval)) {x | x i ∈ S} = volume S := by
  have : {x : ι → unitInterval | x i ∈ S} =
      Set.pi Set.univ (fun j => if j = i then S else Set.univ) := by
    ext x; simp
  rw [this, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem seed_arrival_prob [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K {s | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} = ENNReal.ofReal (I.lam u) := by
  classical
  have : {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} =
      {x : Fin U → unitInterval | x u ∈ {y : unitInterval | (y : ℝ) ≤ I.lam u}} ×ˢ Set.univ := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    volume_le _ (I.lam_nonneg u) (I.lam_le_one u)]

theorem seed_service_prob [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    seedLaw U K {s | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      ENNReal.ofReal (I.mu u k) := by
  classical
  have : {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      Set.univ ×ˢ ({x : Fin U × Fin K → unitInterval |
        x (u, k) ∈ {y : unitInterval | (y : ℝ) ≤ I.mu u k}} ×ˢ Set.univ) := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, pi_coord, volume_le _ (I.mu_nonneg u k) (I.mu_le_one u k)]

theorem integral_aS [NeZero K] (I : Instance U K) (u : Fin U) :
    ∫ s, aS I u s ∂(seedLaw U K) = I.lam u := by
  have hm : MeasurableSet {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} :=
    measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
      measurable_const
  have : aS I u = {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u}.indicator 1 := by
    funext s; unfold aS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_arrival_prob,
    ENNReal.toReal_ofReal (I.lam_nonneg u)]

theorem integral_rS [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    ∫ s, rS I u k s ∂(seedLaw U K) = I.mu u k := by
  have hm : MeasurableSet {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} :=
    measurableSet_le (measurable_subtype_coe.comp
      ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const
  have : rS I u k = {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k}.indicator 1 := by
    funext s; unfold rS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_service_prob,
    ENNReal.toReal_ofReal (I.mu_nonneg u k)]

theorem aS_mem (I : Instance U K) (u : Fin U) (s : Seed U K) : aS I u s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold aS; split_ifs <;> simp

theorem rS_mem (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) :
    rS I u k s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rS; split_ifs <;> simp

/-! ### Hoeffding for a function of one seed, summed over a finite set of slots -/

theorem integral_coord [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (l : ℕ) :
    ∫ x, g (x l) ∂(μs U K) = ∫ s, g s ∂(seedLaw U K) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw U K) l)
  rw [← h.map_eq, integral_map (measurable_pi_apply l).aemeasurable hg.aestronglyMeasurable]

/-- Hoeffding's inequality for `∑_{l ∈ S} g(seed l)` with `g` valued in `[a, a + 2]`. -/
theorem hoeffding_seed [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (a : ℝ)
    (hga : ∀ s, g s ∈ Set.Icc a (a + 2)) (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (μs U K).real {y | x ≤ ∑ l ∈ S, (g (y l) - ∫ s, g s ∂(seedLaw U K))} ≤
      Real.exp (-x ^ 2 / (2 * S.card)) := by
  set m := ∫ s, g s ∂(seedLaw U K)
  have hind : iIndepFun (fun (l : ℕ) (y : ℕ → Seed U K) => (fun s => g s - m) (y l)) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ s => g s - m)
      (fun _ => hg.sub_const m)
  have hsub : ∀ l ∈ S, HasSubgaussianMGF (fun y : ℕ → Seed U K => g (y l) - m) 1 (μs U K) := by
    intro l _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μs U K) (X := fun y => g (y l)) (a := a)
      (b := a + 2) (hg.comp (measurable_pi_apply l)).aemeasurable
      (Filter.Eventually.of_forall fun y => hga (y l))
    rw [integral_coord g hg l] at h
    have hc : ((‖a + 2 - a‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : a + 2 - a = 2 := by ring
      rw [this]
      ext
      simp
    rw [hc] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 1) (s := S) hsub hx
  simpa using h

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem eps_pos (I : Instance U K) (u : Fin U) : 0 < I.eps u := by
  unfold Instance.eps Instance.muStar; linarith [I.stable u]

/-- `exp(-4 log t) = t⁻⁴`. -/
theorem exp_neg_four_log (t : ℝ) (ht : 0 < t) : Real.exp (-(4 * Real.log t)) = 1 / t ^ 4 := by
  rw [Real.exp_neg, show 4 * Real.log t = Real.log (t ^ 4) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), one_div]

/-- One summand of the union bound in Lemma 15. -/
theorem lemma15_single [NeZero K] (I : Instance U K) (u : Fin U) (t t₂ s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) (hs₂ : s ≤ t₂) :
    (μs U K).real {y | 2 * Real.log t / I.eps u ≤
        ∑ l ∈ Finset.Ioc (t₂ - s) t₂, (aS I u (y l) - rS I u (I.kstar u) (y l))} ≤
      1 / (t : ℝ) ^ 4 := by
  set g : Seed U K → ℝ := fun z => aS I u z - rS I u (I.kstar u) z with hg
  have hgm : Measurable g := (meas_aS I u).sub (meas_rS I u _)
  have hgI : ∫ z, g z ∂(seedLaw U K) = -I.eps u := by
    rw [hg, integral_sub, integral_aS, integral_rS]
    · unfold Instance.eps Instance.muStar; ring
    · exact Integrable.of_mem_Icc 0 1 (meas_aS I u).aemeasurable
        (Filter.Eventually.of_forall (aS_mem I u))
    · exact Integrable.of_mem_Icc 0 1 (meas_rS I u _).aemeasurable
        (Filter.Eventually.of_forall (rS_mem I u _))
  have hga : ∀ z, g z ∈ Set.Icc (-1 : ℝ) (-1 + 2) := by
    intro z
    have h1 := aS_mem I u z
    have h2 := rS_mem I u (I.kstar u) z
    simp only [Set.mem_Icc] at h1 h2 ⊢
    constructor <;> simp only [hg] <;> linarith
  have heps := eps_pos I u
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  set c := 2 * Real.log t / I.eps u with hc
  have hc0 : 0 ≤ c := by positivity
  have hcard : (Finset.Ioc (t₂ - s) t₂).card = s := by
    rw [Nat.card_Ioc]; omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 ≤ I.eps u * s + c := by positivity
  have hsub : {y : ℕ → Seed U K | c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂, g (y l)} ⊆
      {y | I.eps u * s + c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂,
        (g (y l) - ∫ z, g z ∂(seedLaw U K))} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, hgI, nsmul_eq_mul]
    linarith
  calc (μs U K).real {y | c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂, g (y l)}
      ≤ (μs U K).real {y | I.eps u * s + c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂,
        (g (y l) - ∫ z, g z ∂(seedLaw U K))} := measureReal_mono hsub
    _ ≤ Real.exp (-(I.eps u * s + c) ^ 2 / (2 * (Finset.Ioc (t₂ - s) t₂).card)) :=
        hoeffding_seed g hgm (-1) hga _ hx
    _ ≤ Real.exp (-(4 * Real.log t)) := by
        apply Real.exp_le_exp.mpr
        rw [hcard]
        have key : 8 * s * Real.log t ≤ (I.eps u * s + c) ^ 2 := by
          have h4 : I.eps u * c = 2 * Real.log t := by
            rw [hc]; field_simp
          nlinarith [sq_nonneg (I.eps u * s - c)]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = 1 / (t : ℝ) ^ 4 := exp_neg_four_log _ htpos

end QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (u : Fin U) (t t₂ : ℕ) (h₁ : 1 ≤ t₂) (h₂ : t₂ ≤ t) :
    I.P.real {ω : Ω U K | 2 * Real.log t / I.eps u ≤
        (Finset.Icc 1 t₂).sup' (Finset.nonempty_Icc.mpr h₁) (fun s =>
          ∑ l ∈ Finset.Ioc (t₂ - s) t₂, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ)))} ≤
      1 / (t : ℝ) ^ 3 := by
  have : NeZero K := ⟨by omega⟩
  have ht : 1 ≤ t := le_trans h₁ h₂
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  set c := 2 * Real.log t / I.eps u with hc
  let T : Set (ℕ → Seed U K) := ⋃ s ∈ Finset.Icc 1 t₂,
    {y | c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂, (aS I u (y l) - rS I u (I.kstar u) (y l))}
  have hsub : {ω : Ω U K | c ≤
        (Finset.Icc 1 t₂).sup' (Finset.nonempty_Icc.mpr h₁) (fun s =>
          ∑ l ∈ Finset.Ioc (t₂ - s) t₂, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ)))} ⊆
      {ω : Ω U K | ω.2 ∈ T} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff] at hω
    obtain ⟨s, hs, hle⟩ := hω
    simp only [Set.mem_ofPred_eq, T, Set.mem_iUnion]
    refine ⟨s, hs, ?_⟩
    simpa only [A_eq, R_eq] using hle
  calc I.P.real _ ≤ I.P.real {ω : Ω U K | ω.2 ∈ T} := measureReal_mono hsub
    _ ≤ (μs U K).real T := P_real_le_seed I T
    _ ≤ ∑ s ∈ Finset.Icc 1 t₂, (μs U K).real
          {y | c ≤ ∑ l ∈ Finset.Ioc (t₂ - s) t₂, (aS I u (y l) - rS I u (I.kstar u) (y l))} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.Icc 1 t₂, 1 / (t : ℝ) ^ 4 := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_Icc] at hs
        exact lemma15_single I u t t₂ s ht hs.1 hs.2
    _ = t₂ * (1 / (t : ℝ) ^ 4) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ t * (1 / (t : ℝ) ^ 4) := by
        gcongr
    _ = 1 / (t : ℝ) ^ 3 := by field_simp
