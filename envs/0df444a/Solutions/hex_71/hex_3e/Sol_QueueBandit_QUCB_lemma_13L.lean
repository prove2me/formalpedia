-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_13L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:38.730257+00:00
-- url     : https://prove2.me/submissions/1217aa9b-b51a-4fed-a513-5462c7ae811d

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late
import Theorems.hex_0a.hex_98.Thm_QueueBandit_QUCB_lemma_12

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

theorem eps_pos' (I : Instance U K) (u : Fin U) : 0 < I.eps u := by
  have := I.stable u; unfold Instance.eps Instance.muStar; linarith

theorem eps_le_one' (I : Instance U K) (u : Fin U) : I.eps u ≤ 1 := by
  unfold Instance.eps Instance.muStar; linarith [I.mu_le_one u (I.kstar u), I.lam_nonneg u]

/-- Hoeffding for `∑_{l ∈ S} (A_u(l) − R_{u k*_u}(l))` (mean `−ε_u` per slot). -/
theorem hoeff_AR [NeZero K] (I : Instance U K) (u : Fin U) (S : Finset ℕ) (c : ℝ)
    (hc : 0 ≤ c + I.eps u * S.card) :
    I.P.real {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ≤
      Real.exp (-(c + I.eps u * S.card) ^ 2 / (2 * S.card)) := by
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
  have hset : {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ⊆
      {ω : Ω U K | ω.2 ∈ {y | c + I.eps u * S.card ≤ ∑ l ∈ S,
        (g (y l) - ∫ z, g z ∂(seedLaw U K))}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, A_eq, R_eq] at hω ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, hgI, nsmul_eq_mul]
    simp only [hg]
    linarith
  calc _ ≤ _ := measureReal_mono hset
    _ ≤ _ := P_real_le_seed I _
    _ ≤ _ := hoeffding_seed g hgm (-1) hga S hc

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open QueueBandit.QUCB

variable {U K : ℕ}

/-- One slot of `Q_u` while the queue stays positive. -/
theorem Q_step_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (j : ℕ) (ω : Ω U K)
    (hQ : A.Q I u (j + 1) ω ≠ 0) :
    (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) +
      ((I.A u (j + 1) ω : ℤ) - (I.R u (I.kstar u) (j + 1) ω : ℤ)) +
      ((explore (j + 1) ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ)) := by
  classical
  have hQd : A.Q I u (j + 1) ω = A.Q I u j ω + I.A u (j + 1) ω - A.S I u (j + 1) ω := rfl
  set κ := (A.kappa I (j + 1) ω).1 u with hκ
  have hS : A.S I u (j + 1) ω = I.R u κ (j + 1) ω := rfl
  have hr1 : I.R u (I.kstar u) (j + 1) ω ≤ 1 := by unfold Instance.R; split_ifs <;> simp
  have hsum_nn : (0 : ℤ) ≤ ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u),
      (A.exploit I u k (j + 1) ω : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hinc : (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) + (I.A u (j + 1) ω : ℤ) -
      (A.S I u (j + 1) ω : ℤ) := by
    rw [hQd] at hQ ⊢
    omega
  have he0 : (0 : ℤ) ≤ (explore (U := U) (K := K) (j + 1) ω : ℤ) := Nat.cast_nonneg _
  by_cases hk : κ = I.kstar u
  · rw [hS, hk] at hinc
    linarith
  · have hs0 : (0 : ℤ) ≤ (A.S I u (j + 1) ω : ℤ) := Nat.cast_nonneg _
    have hr1' : (I.R u (I.kstar u) (j + 1) ω : ℤ) ≤ 1 := by exact_mod_cast hr1
    by_cases he : explore (U := U) (K := K) (j + 1) ω = 0
    · have hex : A.exploit I u κ (j + 1) ω = 1 := by
        unfold QUCBRule.exploit
        rw [if_pos ⟨he, rfl⟩]
      have hmem : κ ∈ Finset.univ.filter (fun k => k ≠ I.kstar u) := by simp [hk]
      have hle : (A.exploit I u κ (j + 1) ω : ℤ) ≤ ∑ k ∈ Finset.univ.filter
          (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ) :=
        Finset.single_le_sum (f := fun k => (A.exploit I u k (j + 1) ω : ℤ))
          (fun _ _ => Nat.cast_nonneg _) hmem
      rw [hex] at hle
      push_cast at hle
      linarith
    · have he1 : explore (U := U) (K := K) (j + 1) ω = 1 := by
        have : explore (U := U) (K := K) (j + 1) ω ≤ 1 := by unfold explore; split_ifs <;> simp
        omega
      rw [he1]
      push_cast
      linarith

/-- Over a window on which the queue never empties. -/
theorem Q_window_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (a b : ℕ) (hab : a ≤ b)
    (ω : Ω U K) (hpos : ∀ l, a < l → l ≤ b → A.Q I u l ω ≠ 0) :
    (A.Q I u b ω : ℤ) ≤ (A.Q I u a ω : ℤ) +
      ∑ l ∈ Finset.Ioc a b, ((I.A u l ω : ℤ) - (I.R u (I.kstar u) l ω : ℤ)) +
      ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℤ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    have h1 := ih (fun l hl1 hl2 => hpos l hl1 (by omega))
    have h2 := Q_step_le A I u n ω (hpos (n + 1) (by omega) le_rfl)
    linarith

/-- The defining properties of `B_u(t)`. -/
theorem B_spec (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (t : ℕ) (ω : Ω U K) :
    A.B I u t ω ≤ t ∧ ∀ l, t - A.B I u t ω < l → l ≤ t → A.Q I u l ω ≠ 0 := by
  classical
  unfold QUCBRule.B
  split_ifs with h
  · have hs := Nat.find_spec h
    refine ⟨hs.1, ?_⟩
    intro l hl hlt hQ
    have hlt' : t - l < Nat.find h := by omega
    have := Nat.find_min h hlt'
    apply this
    refine ⟨by omega, ?_⟩
    rw [show t - (t - l) = l by omega]
    exact hQ
  · refine ⟨le_rfl, ?_⟩
    intro l _ hlt hQ
    exact h ⟨t - l, by omega, by rw [show t - (t - l) = l by omega]; exact hQ⟩

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁ ∩ ℰ₂`, explore plus sub-optimal exploit over a late window is at most `K w`. -/
theorem window_EI_le (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U) (t a b : ℕ)
    (ha : ⌊w β t⌋₊ ≤ a) (hb : b ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1 I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      K * w β t := by
  have hz : ∀ l ∈ Finset.Ioc a b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  have h2' := h2
  simp only [E2, Set.mem_ofPred_eq] at h2'
  refine le_trans ?_ h2'
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _; positivity

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁`, explore plus sub-optimal exploit over a late sub-window `(c, b] ⊆ (a, b]` is at most
the explore count over `(a, b]`. -/
theorem window_EI_le_explore (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U)
    (t a c b : ℕ) (ha : ⌊w β t⌋₊ ≤ a) (hac : a ≤ c) (hb : b ≤ t) (ω : Ω U K)
    (h1 : ω ∈ A.E1 I β t) :
    ∑ l ∈ Finset.Ioc c b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      ((∑ l ∈ Finset.Ioc a b, explore l ω : ℕ) : ℝ) := by
  have hz : ∀ l ∈ Finset.Ioc c b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _; positivity

/-- `log³ a − log³ c ≤ 3 log² a · (a − c)/c` for `1 ≤ c ≤ a`. -/
theorem log_cube_sub_le (a c : ℝ) (hc : 1 ≤ c) (hca : c ≤ a) :
    Real.log a ^ 3 - Real.log c ^ 3 ≤ 3 * Real.log a ^ 2 * ((a - c) / c) := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hla : Real.log c ≤ Real.log a := Real.log_le_log hc0 hca
  have hd : Real.log a - Real.log c ≤ (a - c) / c := by
    rw [← Real.log_div (by linarith) hc0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < a / c from div_pos (by linarith) hc0)
    rw [sub_div, div_self hc0.ne'] ; linarith
  have hfac : Real.log a ^ 3 - Real.log c ^ 3 = (Real.log a - Real.log c) *
      (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2) := by ring
  have hsq : Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 ≤ 3 * Real.log a ^ 2 := by
    nlinarith
  have hsq0 : 0 ≤ Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 := by
    have : 0 ≤ Real.log a * Real.log c := mul_nonneg (by linarith) hlc
    positivity
  have hd0 : 0 ≤ Real.log a - Real.log c := by linarith
  rw [hfac]
  calc (Real.log a - Real.log c) * (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2)
      ≤ ((a - c) / c) * (3 * Real.log a ^ 2) := mul_le_mul hd hsq hsq0 (le_trans hd0 hd)
    _ = _ := by ring

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁ ∩ ℰ₂`, explore plus sub-optimal exploit over a late window is at most `K w`. -/
theorem window_EI_le_late (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U) (t a b : ℕ)
    (ha : (lateStart K β t) ≤ a) (hb : b ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1late I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      K * w β t := by
  have hz : ∀ l ∈ Finset.Ioc a b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  have h2' := h2
  simp only [E2, Set.mem_ofPred_eq] at h2'
  refine le_trans ?_ h2'
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _; positivity


/-- On `ℰ₁`, explore plus sub-optimal exploit over a late sub-window `(c, b] ⊆ (a, b]` is at most
the explore count over `(a, b]`. -/
theorem window_EI_le_explore_late (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U)
    (t a c b : ℕ) (ha : (lateStart K β t) ≤ a) (hac : a ≤ c) (hb : b ≤ t) (ω : Ω U K)
    (h1 : ω ∈ A.E1late I β t) :
    ∑ l ∈ Finset.Ioc c b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      ((∑ l ∈ Finset.Ioc a b, explore l ω : ℕ) : ℝ) := by
  have hz : ∀ l ∈ Finset.Ioc c b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _; positivity



/-- At most one server is assigned to queue `u` in a slot. -/
theorem sum_exploit_le_one_late (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K) :
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l ω ≤ 1 := by
  classical
  calc ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l ω
      ≤ ∑ k : Fin K, A.exploit I u k l ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ k : Fin K, (if (A.kappa I l ω).1 u = k then 1 else 0) := by
        apply Finset.sum_le_sum; intro k _
        unfold QUCBRule.exploit; split_ifs with h1 h2 <;> simp_all
    _ = 1 := by rw [Finset.sum_ite_eq]; simp

/-- Pathwise bound behind Lemma 13: on `ℰ₁ ∩ ℰ₂`, `Q_u(l) ≤ Q*_u(l) + K w + ⌊w⌋`. -/
theorem Q_le_on_good_late (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K) (A : QUCBRule U K) (β : ℝ)
    (u : Fin U) (t l : ℕ) (hl₁ : 1 ≤ l) (hlt : l ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1late I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    (A.Q I u l ω : ℝ) ≤ I.Qstar u l ω + K * w β t + (lateStart K β t) := by
  classical
  have h12 := QueueBandit.QUCB.lemma_12 hUK hK I A u l hl₁ ω
  set g : ℕ → ℕ := fun l' =>
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), A.exploit I u k l' ω with hg
  have hsub : Finset.Ioc (l - A.B I u l ω) l ⊆ Finset.Ioc 0 l :=
    Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
  have hA : ((A.Q I u l ω : ℤ) - I.Qstar u l ω) ≤
      ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℤ) + ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℤ) := by
    refine h12.trans ?_
    rw [← Finset.sum_add_distrib]
    refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)) ?_
    apply Finset.sum_congr rfl; intro x _; simp [hg]
  -- explore part
  have hE : ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℝ) ≤ K * w β t := by
    have h2' := h2
    simp only [E2, Set.mem_ofPred_eq] at h2'
    refine le_trans ?_ h2'
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _; positivity
  -- exploit part
  have hzero : ∀ l' ∈ Finset.Ioc 0 l, (lateStart K β t) < l' → g l' = 0 := by
    intro l' hl' hlw
    have h1' := h1
    simp only [QUCBRule.E1late, Set.mem_ofPred_eq] at h1'
    have hmem : l' ∈ Finset.Ioc (lateStart K β t) t := by
      simp only [Finset.mem_Ioc] at hl' ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l' hmem
    exact (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
  have hG : ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ) ≤ (lateStart K β t) := by
    calc ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ)
        ≤ ∑ l' ∈ Finset.Ioc 0 l, (if l' ≤ (lateStart K β t) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro l' hl'
          by_cases hc : l' ≤ (lateStart K β t)
          · rw [if_pos hc]; exact_mod_cast sum_exploit_le_one_late A I u l' ω
          · rw [if_neg hc, hzero l' hl' (by omega)]; simp
      _ = ((Finset.Ioc 0 l).filter (fun l' => l' ≤ (lateStart K β t))).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      _ ≤ (Finset.Ioc 0 (lateStart K β t)).card := by
          gcongr
          intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioc] at hi ⊢; omega
      _ = (lateStart K β t) := by simp
  have hAr : (A.Q I u l ω : ℝ) - I.Qstar u l ω ≤
      ∑ l' ∈ Finset.Ioc 0 l, (explore l' ω : ℝ) + ∑ l' ∈ Finset.Ioc 0 l, (g l' : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hA
    push_cast at this
    exact this
  linarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem meas_seed (t : ℕ) : Measurable fun ω : Ω U K => ω.2 t :=
  (measurable_pi_apply t).comp measurable_snd

theorem meas_A (I : Instance U K) (u : Fin U) (t : ℕ) : Measurable (I.A u t) := by
  unfold Instance.A
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).1 u : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply u).comp (measurable_fst.comp (meas_seed t)))
  exact measurableSet_le this measurable_const

theorem meas_R (I : Instance U K) (u : Fin U) (k : Fin K) (t : ℕ) : Measurable (I.R u k t) := by
  unfold Instance.R
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).2.1 (u, k) : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply (u, k)).comp
      (measurable_fst.comp (measurable_snd.comp (meas_seed t))))
  exact measurableSet_le this measurable_const

theorem meas_Qstar (I : Instance U K) (u : Fin U) (t : ℕ) :
    Measurable (I.Qstar u t) := by
  induction t with
  | zero => exact (measurable_pi_apply u).comp measurable_fst
  | succ t ih =>
    show Measurable fun ω => I.Qstar u t ω + I.A u (t + 1) ω - I.R u (I.kstar u) (t + 1) ω
    exact (ih.add (meas_A I u _)).sub (meas_R I u _ _)

/-- `Q*_u(l)` only depends on `Q(0)` and the seeds of slots `≤ l`. -/
theorem Qstar_congr (I : Instance U K) (u : Fin U) (l : ℕ) (ω ω' : Ω U K) (h1 : ω.1 = ω'.1)
    (h2 : ∀ i ≤ l, ω.2 i = ω'.2 i) : I.Qstar u l ω = I.Qstar u l ω' := by
  induction l with
  | zero => simp [Instance.Qstar, h1]
  | succ l ih =>
    show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω =
      I.Qstar u l ω' + I.A u (l + 1) ω' - I.R u (I.kstar u) (l + 1) ω'
    rw [ih (fun i hi => h2 i (by omega))]
    unfold Instance.A Instance.R
    rw [h2 (l + 1) le_rfl]

/-! ### Seed cells -/

/-- Arrival without service on the optimal link. -/
def cellUp (I : Instance U K) (u : Fin U) : Set (Seed U K) :=
  {z | ((z.1 u : unitInterval) : ℝ) ≤ I.lam u ∧ I.muStar u < ((z.2.1 (u, I.kstar u) : unitInterval) : ℝ)}

/-- Service on the optimal link without arrival. -/
def cellDown (I : Instance U K) (u : Fin U) : Set (Seed U K) :=
  {z | I.lam u < ((z.1 u : unitInterval) : ℝ) ∧ ((z.2.1 (u, I.kstar u) : unitInterval) : ℝ) ≤ I.muStar u}

theorem meas_zu (u : Fin U) : Measurable fun z : Seed U K => ((z.1 u : unitInterval) : ℝ) :=
  measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst)

theorem meas_zr (p : Fin U × Fin K) :
    Measurable fun z : Seed U K => ((z.2.1 p : unitInterval) : ℝ) :=
  measurable_subtype_coe.comp ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd))

theorem meas_cellUp (I : Instance U K) (u : Fin U) : MeasurableSet (cellUp I u) :=
  (measurableSet_le (meas_zu u) measurable_const).inter
    (measurableSet_lt measurable_const (meas_zr _))

theorem meas_cellDown (I : Instance U K) (u : Fin U) : MeasurableSet (cellDown I u) :=
  (measurableSet_lt measurable_const (meas_zu u)).inter
    (measurableSet_le (meas_zr _) measurable_const)

theorem volume_gt (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | p < (y : ℝ)} = ENNReal.ofReal (1 - p) := by
  have hc : {y : unitInterval | p < (y : ℝ)} = {y : unitInterval | (y : ℝ) ≤ p}ᶜ := by
    ext y; simp
  rw [hc, measure_compl (measurableSet_le measurable_subtype_coe measurable_const)
    (measure_ne_top _ _), measure_univ, volume_le p h0 h1, ENNReal.ofReal_sub _ h0,
    ENNReal.ofReal_one]

theorem muStar_mem (I : Instance U K) (u : Fin U) : 0 ≤ I.muStar u ∧ I.muStar u ≤ 1 :=
  ⟨I.mu_nonneg _ _, I.mu_le_one _ _⟩

theorem prob_cellUp [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellUp I u) = ENNReal.ofReal (I.lam u * (1 - I.muStar u)) := by
  classical
  have : cellUp I u = {x : Fin U → unitInterval | x u ∈ {y : unitInterval | (y : ℝ) ≤ I.lam u}} ×ˢ
      ({x : Fin U × Fin K → unitInterval | x (u, I.kstar u) ∈
        {y : unitInterval | I.muStar u < (y : ℝ)}} ×ˢ Set.univ) := by
    ext z; simp [cellUp]
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    pi_coord, volume_le _ (I.lam_nonneg u) (I.lam_le_one u),
    volume_gt _ (muStar_mem I u).1 (muStar_mem I u).2,
    ← ENNReal.ofReal_mul (I.lam_nonneg u)]

theorem prob_cellDown [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellDown I u) = ENNReal.ofReal ((1 - I.lam u) * I.muStar u) := by
  classical
  have : cellDown I u = {x : Fin U → unitInterval | x u ∈ {y : unitInterval | I.lam u < (y : ℝ)}} ×ˢ
      ({x : Fin U × Fin K → unitInterval | x (u, I.kstar u) ∈
        {y : unitInterval | (y : ℝ) ≤ I.muStar u}} ×ˢ Set.univ) := by
    ext z; simp [cellDown]
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    pi_coord, volume_gt _ (I.lam_nonneg u) (I.lam_le_one u),
    volume_le _ (muStar_mem I u).1 (muStar_mem I u).2,
    ← ENNReal.ofReal_mul (by linarith [I.lam_le_one u])]

theorem disj_cells (I : Instance U K) (u : Fin U) : Disjoint (cellUp I u) (cellDown I u) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact absurd h1.1 (not_le.mpr h2.1)

theorem prob_cellStay [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ =
      ENNReal.ofReal (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) := by
  have h1 := I.lam_nonneg u
  have h2 := I.lam_le_one u
  have h3 := muStar_mem I u
  rw [measure_compl ((meas_cellUp I u).union (meas_cellDown I u)) (measure_ne_top _ _),
    measure_univ, measure_union (disj_cells I u) (meas_cellDown I u), prob_cellUp, prob_cellDown,
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by nlinarith)]
  ring_nf

/-! ### One step of the genie chain, for a fixed initial state -/

/-- The section of a set of sample points at a fixed initial queue vector. -/
theorem section_prob_step [NeZero K] (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ)
    (S : Set ℕ) (T : Set (Seed U K)) (hT : MeasurableSet T) :
    μs U K {s | I.Qstar u l (x, s) ∈ S ∧ s (l + 1) ∈ T} =
      μs U K {s | I.Qstar u l (x, s) ∈ S} * seedLaw U K T := by
  classical
  have hind : iIndepFun (fun (i : ℕ) (s : ℕ → Seed U K) => s i) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ => id) (fun _ => measurable_id)
  have hI := hind.indepFun_finset (Finset.range (l + 1)) {l + 1} (by simp)
    (fun i => measurable_pi_apply i)
  let z0 : Seed U K := (fun _ => 0, fun _ => 0, 0, ⟨0, Nat.pos_of_neZero K⟩)
  let ext : (Finset.range (l + 1) → Seed U K) → (ℕ → Seed U K) := fun v i =>
    if h : i ∈ Finset.range (l + 1) then v ⟨i, h⟩ else z0
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ Finset.range (l + 1)
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  let A : Set (Finset.range (l + 1) → Seed U K) := {v | I.Qstar u l (x, ext v) ∈ S}
  have hA : MeasurableSet A :=
    ((meas_Qstar I u l).comp (measurable_const.prodMk hext)) (Set.to_countable S).measurableSet
  let B : Set (({l + 1} : Finset ℕ) → Seed U K) := {v | v ⟨l + 1, by simp⟩ ∈ T}
  have hB : MeasurableSet B := (measurable_pi_apply _) hT
  have hpre : ∀ s : ℕ → Seed U K, I.Qstar u l (x, ext (fun i => s i)) = I.Qstar u l (x, s) := by
    intro s
    refine Qstar_congr I u l (x, ext (fun i => s i)) (x, s) rfl ?_
    intro i hi
    have : i ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
    show ext (fun i => s i) i = s i
    simp only [ext, dif_pos this]
  have e1 : (fun s (i : Finset.range (l + 1)) => s (i : ℕ)) ⁻¹' A = {s | I.Qstar u l (x, s) ∈ S} := by
    ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]; rw [hpre]
  have e2 : (fun (s : ℕ → Seed U K) (i : ({l + 1} : Finset ℕ)) => s (i : ℕ)) ⁻¹' B = {s | s (l + 1) ∈ T} := by
    ext s; simp [B]
  have h := hI.measure_inter_preimage_eq_mul A B hA hB
  rw [e1, e2] at h
  have e3 : (μs U K) {s | s (l + 1) ∈ T} = seedLaw U K T := by
    have := Measure.map_apply (μ := μs U K) (measurable_pi_apply (l + 1)) hT
    rw [Measure.infinitePi_map_eval] at this
    rw [this]; rfl
  rw [← e3, ← h]
  rfl
/-! ### The one-step recursion for a fixed initial state -/

theorem meas_sec (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ) :
    Measurable fun s : ℕ → Seed U K => I.Qstar u l (x, s) :=
  (meas_Qstar I u l).comp (measurable_const.prodMk measurable_id)

theorem meas_piece (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ) (S : Set ℕ)
    (T : Set (Seed U K)) (hT : MeasurableSet T) :
    MeasurableSet {s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ S ∧ s (l + 1) ∈ T} :=
  ((meas_sec I u l x) (Set.to_countable S).measurableSet).inter ((measurable_pi_apply (l + 1)) hT)

theorem Qstar_succ_up (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h : ω.2 (l + 1) ∈ cellUp I u) : I.Qstar u (l + 1) ω = I.Qstar u l ω + 1 := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  have hA : I.A u (l + 1) ω = 1 := by unfold Instance.A; rw [if_pos h.1]
  have hR : I.R u (I.kstar u) (l + 1) ω = 0 := by
    unfold Instance.R; rw [if_neg (show ¬ _ ≤ I.mu u (I.kstar u) from not_le.mpr h.2)]
  rw [hA, hR]; rfl

theorem Qstar_succ_down (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h : ω.2 (l + 1) ∈ cellDown I u) : I.Qstar u (l + 1) ω = I.Qstar u l ω - 1 := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  have hA : I.A u (l + 1) ω = 0 := by unfold Instance.A; rw [if_neg (not_le.mpr h.1)]
  have hR : I.R u (I.kstar u) (l + 1) ω = 1 := by
    unfold Instance.R; rw [if_pos (show _ ≤ I.mu u (I.kstar u) from h.2)]
  rw [hA, hR]; rfl

theorem Qstar_succ_stay (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h1 : ω.2 (l + 1) ∉ cellUp I u) (h2 : ω.2 (l + 1) ∉ cellDown I u) :
    I.Qstar u (l + 1) ω = I.Qstar u l ω := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  simp only [cellUp, cellDown, Set.mem_ofPred_eq, not_and, not_lt, not_le,
    Instance.muStar] at h1 h2
  unfold Instance.A Instance.R
  by_cases ha : (((ω.2 (l + 1)).1 u : unitInterval) : ℝ) ≤ I.lam u
  · have hr := h1 ha
    rw [if_pos ha, if_pos hr]; omega
  · have hr : ¬ (((ω.2 (l + 1)).2.1 (u, I.kstar u) : unitInterval) : ℝ) ≤ I.mu u (I.kstar u) :=
      fun hr => absurd (h2 (not_le.mp ha)) (not_lt.mpr hr)
    rw [if_neg ha, if_neg hr]; omega

theorem step_section [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) (hn : 1 ≤ n)
    (x : Fin U → ℕ) :
    μs U K {s | n ≤ I.Qstar u (l + 1) (x, s)} =
      μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ +
      μs U K {s | n - 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u) +
      μs U K {s | n + 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellDown I u) := by
  have hst := ((meas_cellUp I u).union (meas_cellDown I u)).compl
  have hset : {s : ℕ → Seed U K | n ≤ I.Qstar u (l + 1) (x, s)} =
      ({s | I.Qstar u l (x, s) ∈ Set.Ici n ∧ s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ} ∪
        {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u}) ∪
        {s | I.Qstar u l (x, s) ∈ Set.Ici (n + 1) ∧ s (l + 1) ∈ cellDown I u} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_compl_iff]
    by_cases hU : s (l + 1) ∈ cellUp I u
    · have hD : s (l + 1) ∉ cellDown I u := Set.disjoint_left.mp (disj_cells I u) hU
      rw [Qstar_succ_up I u l (x, s) hU]
      constructor
      · intro h; exact Or.inl (Or.inr ⟨by omega, hU⟩)
      · rintro ((⟨_, h'⟩ | ⟨h, _⟩) | ⟨_, h'⟩)
        · exact absurd (Or.inl hU) h'
        · omega
        · exact absurd h' hD
    · by_cases hD : s (l + 1) ∈ cellDown I u
      · rw [Qstar_succ_down I u l (x, s) hD]
        constructor
        · intro h; exact Or.inr ⟨by omega, hD⟩
        · rintro ((⟨_, h'⟩ | ⟨_, h'⟩) | ⟨h, _⟩)
          · exact absurd (Or.inr hD) h'
          · exact absurd h' hU
          · omega
      · rw [Qstar_succ_stay I u l (x, s) hU hD]
        constructor
        · intro h; exact Or.inl (Or.inl ⟨h, fun h' => h'.elim hU hD⟩)
        · rintro ((⟨h, _⟩ | ⟨_, h'⟩) | ⟨_, h'⟩)
          · exact h
          · exact absurd h' hU
          · exact absurd h' hD
  have hd1 : Disjoint {s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ Set.Ici n ∧
      s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ}
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u} := by
    rw [Set.disjoint_left]; intro s h1 h2; exact h1.2 (Or.inl h2.2)
  have hd2 : Disjoint ({s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ Set.Ici n ∧
      s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ} ∪
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u})
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n + 1) ∧ s (l + 1) ∈ cellDown I u} := by
    rw [Set.disjoint_left]; intro s h1 h2
    rcases h1 with h1 | h1
    · exact h1.2 (Or.inr h2.2)
    · exact Set.disjoint_left.mp (disj_cells I u) h1.2 h2.2
  rw [hset, measure_union hd2 (meas_piece I u l x _ _ (meas_cellDown I u)),
    measure_union hd1 (meas_piece I u l x _ _ (meas_cellUp I u)),
    section_prob_step I u l x _ _ hst, section_prob_step I u l x _ _ (meas_cellUp I u),
    section_prob_step I u l x _ _ (meas_cellDown I u)]
  rfl


/-! ### Integrating over the initial state -/

theorem meas_Qge (I : Instance U K) (u : Fin U) (l n : ℕ) :
    MeasurableSet {ω : Ω U K | n ≤ I.Qstar u l ω} :=
  measurableSet_le measurable_const (meas_Qstar I u l)

theorem P_Qge [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) :
    I.P {ω | n ≤ I.Qstar u l ω} = ∫⁻ x, μs U K {s | n ≤ I.Qstar u l (x, s)} ∂I.initLaw := by
  rw [Instance.P, Measure.prod_apply (meas_Qge I u l n)]
  rfl

theorem meas_kfun [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) :
    Measurable fun x : Fin U → ℕ => μs U K {s | n ≤ I.Qstar u l (x, s)} :=
  measurable_measure_prodMk_left (ν := μs U K) (meas_Qge I u l n)

theorem initLaw_ge (I : Instance U K) (u : Fin U) (n : ℕ) :
    I.initLaw {q | n ≤ q u} ≤ ENNReal.ofReal (I.rho u ^ n) := by
  classical
  rw [Instance.initLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N : ℕ := F.sup (fun q => Finset.univ.sup q) + n + 1
  let Sv : Fin U → Finset ℕ := fun v => if v = u then Finset.Ico n N else Finset.range N
  have hnn : ∀ q : Fin U → ℕ, 0 ≤ ∏ v, (1 - I.rho v) * I.rho v ^ q v := by
    intro q
    exact Finset.prod_nonneg fun v _ =>
      mul_nonneg (by linarith [rho_le_one I v]) (pow_nonneg (rho_nonneg I v) _)
  have h1 : ∑ q ∈ F, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) *
      Measure.dirac q {q | n ≤ q u} ≤
      ∑ q ∈ Fintype.piFinset Sv, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) := by
    calc ∑ q ∈ F, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) *
          Measure.dirac q {q | n ≤ q u}
        = ∑ q ∈ F.filter (fun q => n ≤ q u),
            ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Measure.dirac_apply]
          by_cases h : n ≤ q u
          · rw [Set.indicator_of_mem (show q ∈ {q : Fin U → ℕ | n ≤ q u} from h), if_pos h]
            simp
          · rw [Set.indicator_of_notMem (show q ∉ {q : Fin U → ℕ | n ≤ q u} from h), if_neg h]
            simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro q hq
          simp only [Finset.mem_filter] at hq
          rw [Fintype.mem_piFinset]
          intro v
          have h1 : q v ≤ Finset.univ.sup q := Finset.le_sup (f := q) (Finset.mem_univ v)
          have h2 : Finset.univ.sup q ≤ F.sup (fun q => Finset.univ.sup q) :=
            Finset.le_sup (f := fun q => Finset.univ.sup q) hq.1
          by_cases hv : v = u
          · subst hv
            simp only [Sv, if_true, Finset.mem_Ico]
            exact ⟨hq.2, by omega⟩
          · simp only [Sv, hv, if_false, Finset.mem_range]
            omega
  refine h1.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q),
    ← Finset.prod_univ_sum (t := Sv) (f := fun v m => (1 - I.rho v) * I.rho v ^ m)]
  apply ENNReal.ofReal_le_ofReal
  have hb : ∀ v, ∑ m ∈ Sv v, (1 - I.rho v) * I.rho v ^ m ≤ if v = u then I.rho u ^ n else 1 := by
    intro v
    by_cases hv : v = u
    · subst hv
      simp only [Sv, if_true]
      rw [Finset.sum_Ico_eq_sub _ (by omega), geom_partial, geom_partial]
      linarith [pow_nonneg (rho_nonneg I v) N]
    · simp only [Sv, hv, if_false]
      rw [geom_partial]
      linarith [pow_nonneg (rho_nonneg I v) N]
  calc ∏ v, ∑ m ∈ Sv v, (1 - I.rho v) * I.rho v ^ m
      ≤ ∏ v, (if v = u then I.rho u ^ n else 1) := by
        apply Finset.prod_le_prod
        · intro v _
          exact Finset.sum_nonneg fun m _ =>
            mul_nonneg (by linarith [rho_le_one I v]) (pow_nonneg (rho_nonneg I v) _)
        · intro v _; exact hb v
    _ = I.rho u ^ n := by simp

theorem P_univ_le [NeZero K] (I : Instance U K) : I.P Set.univ ≤ 1 := by
  rw [Instance.P, ← Set.univ_prod_univ, Measure.prod_prod]
  calc I.initLaw Set.univ * μs U K Set.univ ≤ 1 * 1 := by
        gcongr
        · exact initLaw_univ_le I
        · exact prob_le_one
    _ = 1 := one_mul 1

/-- The genie queue keeps the geometric tail of its stationary law:
`P(Q*_u(l) ≥ n) ≤ ρ_u ^ n` for all `l`. -/
theorem Qstar_tail [NeZero K] (I : Instance U K) (u : Fin U) :
    ∀ l n : ℕ, I.P {ω | n ≤ I.Qstar u l ω} ≤ ENNReal.ofReal (I.rho u ^ n) := by
  have hl0 := I.lam_nonneg u
  have hl1 := I.lam_le_one u
  have hm := muStar_mem I u
  have hst : I.lam u < I.muStar u := I.stable u
  have hq : 0 < (1 - I.lam u) * I.muStar u := mul_pos (by linarith) (by linarith)
  have hρ0 := rho_nonneg I u
  have hrho : I.rho u * ((1 - I.lam u) * I.muStar u) = I.lam u * (1 - I.muStar u) := by
    unfold Instance.rho Instance.muStar at *; rw [div_mul_cancel₀ _ hq.ne']
  intro l
  induction l with
  | zero =>
    intro n
    have : {ω : Ω U K | n ≤ I.Qstar u 0 ω} = {q : Fin U → ℕ | n ≤ q u} ×ˢ Set.univ := by
      ext ω; simp [Instance.Qstar]
    rw [this, Instance.P, Measure.prod_prod, measure_univ, mul_one]
    exact initLaw_ge I u n
  | succ l ih =>
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      calc I.P _ ≤ I.P Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ 1 := P_univ_le I
        _ = ENNReal.ofReal (I.rho u ^ 0) := by simp
    · rw [P_Qge]
      simp_rw [step_section I u l n hn]
      have hm1 : Measurable fun x : Fin U → ℕ =>
          μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ +
          μs U K {s | n - 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u) :=
        ((meas_kfun I u l n).mul_const _).add ((meas_kfun I u l (n - 1)).mul_const _)
      have hm2 : Measurable fun x : Fin U → ℕ =>
          μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ :=
        (meas_kfun I u l n).mul_const _
      rw [lintegral_add_left hm1, lintegral_add_left hm2,
        lintegral_mul_const _ (meas_kfun I u l n), lintegral_mul_const _ (meas_kfun I u l (n - 1)),
        lintegral_mul_const _ (meas_kfun I u l (n + 1)), ← P_Qge, ← P_Qge, ← P_Qge,
        prob_cellStay, prob_cellUp, prob_cellDown]
      have e0 := ih n
      have e1 := ih (n - 1)
      have e2 := ih (n + 1)
      have hsP : 0 ≤ 1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u := by nlinarith
      calc _ ≤ ENNReal.ofReal (I.rho u ^ n) *
              ENNReal.ofReal (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) +
            ENNReal.ofReal (I.rho u ^ (n - 1)) * ENNReal.ofReal (I.lam u * (1 - I.muStar u)) +
            ENNReal.ofReal (I.rho u ^ (n + 1)) * ENNReal.ofReal ((1 - I.lam u) * I.muStar u) := by
            gcongr
        _ = ENNReal.ofReal (I.rho u ^ n *
              (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) +
            I.rho u ^ (n - 1) * (I.lam u * (1 - I.muStar u)) +
            I.rho u ^ (n + 1) * ((1 - I.lam u) * I.muStar u)) := by
            have hup : 0 ≤ I.lam u * (1 - I.muStar u) := mul_nonneg hl0 (by linarith)
            have hdn : 0 ≤ (1 - I.lam u) * I.muStar u := hq.le
            rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (pow_nonneg hρ0 _) hsP)
                (mul_nonneg (pow_nonneg hρ0 _) hup)) (mul_nonneg (pow_nonneg hρ0 _) hdn),
              ENNReal.ofReal_add (mul_nonneg (pow_nonneg hρ0 _) hsP)
                (mul_nonneg (pow_nonneg hρ0 _) hup),
              ENNReal.ofReal_mul (pow_nonneg hρ0 _), ENNReal.ofReal_mul (pow_nonneg hρ0 _),
              ENNReal.ofReal_mul (pow_nonneg hρ0 _)]
        _ = ENNReal.ofReal (I.rho u ^ n) := by
            congr 1
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            rw [← hrho]
            ring

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- `ρ_u ≤ ((1 − ε_u)/(1 + ε_u))²`, using `λ(1 − μ*) ≤ ((1 − ε)/2)²`. -/
theorem rho_le_sq (I : Instance U K) (u : Fin U) :
    I.rho u ≤ ((1 - I.eps u) / (1 + I.eps u)) ^ 2 := by
  have hl0 := I.lam_nonneg u
  have hm := muStar_mem I u
  have hst : I.lam u < I.muStar u := I.stable u
  have hq : 0 < (1 - I.lam u) * I.muStar u := mul_pos (by linarith [I.lam_le_one u]) (by linarith)
  unfold Instance.rho
  rw [div_pow, div_le_div_iff₀ hq (by
    unfold Instance.eps; nlinarith)]
  unfold Instance.eps
  nlinarith [sq_nonneg (I.lam u - (1 - I.muStar u)), mul_nonneg hl0 (sub_nonneg.mpr hm.2),
    sub_pos.mpr hst]

/-- The tail of the genie queue beyond `w`. -/
theorem Qstar_gt_w [NeZero K] (I : Instance U K) (u : Fin U) (l t : ℕ) (W : ℝ) (ht : 1 ≤ t)
    (hW : 2 * Real.log t / I.eps u ≤ W) :
    I.P.real {ω | ⌊W⌋₊ + 1 ≤ I.Qstar u l ω} ≤ 1 / (t : ℝ) ^ 3 := by
  have heps : 0 < I.eps u := by
    have := I.stable u; unfold Instance.eps Instance.muStar; linarith
  have heps1 : I.eps u ≤ 1 := by
    unfold Instance.eps Instance.muStar; linarith [I.mu_le_one u (I.kstar u), I.lam_nonneg u]
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  set n := ⌊W⌋₊ + 1 with hn
  have hW0 : 0 ≤ W := le_trans (by positivity) hW
  have hnW : W ≤ n := by rw [hn]; push_cast; exact (Nat.lt_floor_add_one W).le
  have h1 : I.P.real {ω | n ≤ I.Qstar u l ω} ≤ I.rho u ^ n := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (rho_nonneg I u) _) (Qstar_tail I u l n)
  refine h1.trans ?_
  set r := (1 - I.eps u) / (1 + I.eps u) with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hrexp : r ≤ Real.exp (-I.eps u) := by
    have : r = 1 + (-(2 * I.eps u / (1 + I.eps u))) := by rw [hr]; field_simp; ring
    rw [this, add_comm]
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]; nlinarith
  calc I.rho u ^ n ≤ (r ^ 2) ^ n := pow_le_pow_left₀ (rho_nonneg I u) (rho_le_sq I u) n
    _ ≤ (Real.exp (-I.eps u) ^ 2) ^ n := by gcongr
    _ = Real.exp (-(2 * I.eps u * n)) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (-(3 * Real.log t)) := by
        apply Real.exp_le_exp.mpr
        have h2 : 2 * Real.log t ≤ I.eps u * W := by
          rwa [div_le_iff₀' heps] at hW
        nlinarith
    _ = 1 / (t : ℝ) ^ 3 := by
        rw [Real.exp_neg, show 3 * Real.log t = Real.log ((t : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), one_div]

end QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t l : ℕ) (hl₁ : 1 ≤ l) (hlt : l ≤ t)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) :
    I.P.real ({ω | 2 * (K : ℝ) * w β t < (A.Q I u l ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t) ≤
      1 / (t : ℝ) ^ 3 := by
  have : NeZero K := ⟨by omega⟩
  have heps : 0 < I.eps u := by
    have := I.stable u; unfold Instance.eps Instance.muStar; linarith
  have ht : 1 ≤ t := le_trans hl₁ hlt
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hw0 : 0 ≤ w β t := Real.rpow_nonneg htpos.le _
  have hlog : 0 < Real.log t := by
    by_contra hneg
    push Not at hneg
    have : w β t / Real.log t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hw0 hneg
    have : 0 < 2 / I.eps u := by positivity
    linarith
  have hW : 2 * Real.log t / I.eps u ≤ w β t := by
    rw [div_le_div_iff₀ heps hlog] at hw
    rw [div_le_iff₀ heps]; linarith
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hsub : {ω | 2 * (K : ℝ) * w β t < (A.Q I u l ω : ℝ)} ∩ A.E1late I β t ∩ E2 β t ⊆
      {ω | ⌊w β t⌋₊ + 1 ≤ I.Qstar u l ω} := by
    rintro ω ⟨⟨hQ, h1⟩, h2⟩
    simp only [Set.mem_ofPred_eq] at hQ ⊢
    have hb := Q_le_on_good_late hUK hK I A β u t l hl₁ hlt ω h1 h2
    have hfl : (⌊w β t⌋₊ : ℝ) ≤ w β t := Nat.floor_le hw0
    have hK1 : (0 : ℝ) ≤ ((K : ℝ) - 1) * w β t := mul_nonneg (by linarith) hw0
    have hls : ((lateStart K β t : ℕ) : ℝ) ≤ ((K : ℝ) - 1) * w β t := Nat.floor_le hK1
    have hgt : (⌊w β t⌋₊ : ℝ) < I.Qstar u l ω := by linarith
    have : ⌊w β t⌋₊ < I.Qstar u l ω := by exact_mod_cast hgt
    omega
  exact (measureReal_mono hsub).trans (Qstar_gt_w I u l t (w β t) ht hW)
