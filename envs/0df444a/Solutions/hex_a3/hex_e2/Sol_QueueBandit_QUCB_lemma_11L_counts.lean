-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_11L_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:51.247953+00:00
-- url     : https://prove2.me/submissions/393967f7-6739-436d-b7ad-d9802c395179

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

theorem meas_dep {α β : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {g : Ω U K → α} (hg : Measurable g) {F : α → Ω U K → β}
    (hF : ∀ a, Measurable (F a)) : Measurable fun ω => F (g ω) ω := by
  have h : Measurable fun p : Ω U K × α => F p.2 p.1 :=
    measurable_from_prod_countable_left (fun a => hF a)
  exact h.comp (measurable_id.prodMk hg)

theorem meas_explore (t : ℕ) : Measurable (explore (U := U) (K := K) t) := by
  unfold explore
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).2.2.1 : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (meas_seed t))))
  exact measurableSet_lt this measurable_const


theorem meas_step (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) :
    Measurable fun ω => A.step I n h ω := by
  have hκ : Measurable fun ω : Ω U K =>
      (if explore (n + 1) ω = 1 then A.X (ω.2 (n + 1)).2.2.2 else A.proj n h (A.sel n h)) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (meas_explore (n + 1)) (measurableSet_singleton 1)
    · exact (measurable_of_countable A.X).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (meas_seed (n + 1)))))
  unfold QUCBRule.step
  refine hκ.prodMk ?_
  refine measurable_pi_lambda _ fun u => ?_
  exact meas_dep (F := fun (κ : Matching U K) ω => I.R u (κ.1 u) (n + 1) ω) hκ
    (fun κ => meas_R I u _ _)

theorem meas_hist (A : QUCBRule U K) (I : Instance U K) (n : ℕ) :
    Measurable (A.hist I n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable fun ω => Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
      (A.step I n (A.hist I n ω) ω)
    refine meas_dep (F := fun h ω => Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h
      (A.step I n h ω)) ih (fun h => ?_)
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using meas_step A I n h
    · simpa using measurable_const


/-- Slot `n + 1` of Q-UCB only reads the seed of slot `n + 1`. -/
theorem step_congr (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) (ω ω' : Ω U K)
    (he : ω.2 (n + 1) = ω'.2 (n + 1)) : A.step I n h ω = A.step I n h ω' := by
  unfold QUCBRule.step explore Instance.R
  rw [he]

/-- The history of the first `n` slots only reads the seeds of slots `1, …, n`. -/
theorem hist_congr (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (ω ω' : Ω U K)
    (he : ∀ i, 1 ≤ i → i ≤ n → ω.2 i = ω'.2 i) : A.hist I n ω = A.hist I n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi1 hi2 => he i hi1 (by omega))
    show Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
        (A.step I n (A.hist I n ω) ω) =
      Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω')
        (A.step I n (A.hist I n ω') ω')
    rw [h1, step_congr A I n _ ω ω' (he (n + 1) (by omega) le_rfl)]

theorem hist_succ (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (ω : Ω U K) :
    A.hist I (n + 1) ω = Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
      (A.step I n (A.hist I n ω) ω) := rfl

theorem count_snoc {n : ℕ} (h : Hist U K n) (e : Matching U K × (Fin U → ℕ)) (u : Fin U)
    (k : Fin K) :
    Hist.count (n := n + 1) (Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h e) u k =
      h.count u k + (if e.1.1 u = k then 1 else 0) := by
  classical
  unfold Hist.count
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem served_snoc {n : ℕ} (h : Hist U K n) (e : Matching U K × (Fin U → ℕ)) (u : Fin U)
    (k : Fin K) :
    Hist.served (n := n + 1) (Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h e) u k =
      h.served u k + (if e.1.1 u = k then e.2 u else 0) := by
  classical
  unfold Hist.served
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- The law of the link uniforms `(V_{uk})` of one slot. -/
noncomputable abbrev linkLaw (U K : ℕ) : Measure (Fin U × Fin K → unitInterval) :=
  Measure.pi fun _ : Fin U × Fin K => (volume : Measure unitInterval)

/-- `R_uk` read from the link uniforms of one slot. -/
noncomputable def rL (I : Instance U K) (u : Fin U) (k : Fin K) (b : Fin U × Fin K → unitInterval) :
    ℝ := if ((b (u, k) : unitInterval) : ℝ) ≤ I.mu u k then 1 else 0

theorem meas_rL (I : Instance U K) (u : Fin U) (k : Fin K) : Measurable (rL I u k) := by
  unfold rL
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const

theorem rL_mem (I : Instance U K) (u : Fin U) (k : Fin K) (b : Fin U × Fin K → unitInterval) :
    rL I u k b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rL; split_ifs <;> simp

theorem integral_rL (I : Instance U K) (u : Fin U) (k : Fin K) :
    ∫ b, rL I u k b ∂linkLaw U K = I.mu u k := by
  classical
  have hS : MeasurableSet {b : Fin U × Fin K → unitInterval | ((b (u, k) : unitInterval) : ℝ) ≤ I.mu u k} :=
    measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const
  have : rL I u k = {b : Fin U × Fin K → unitInterval |
      ((b (u, k) : unitInterval) : ℝ) ≤ I.mu u k}.indicator 1 := by
    funext b; unfold rL; by_cases h : ((b (u, k) : unitInterval) : ℝ) ≤ I.mu u k
    · rw [if_pos h, Set.indicator_of_mem (show b ∈ _ from h)]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (show b ∉ _ from h)]
  rw [this, integral_indicator_one hS, measureReal_def]
  have h2 := pi_coord (ι := Fin U × Fin K) (u, k) {y : unitInterval | (y : ℝ) ≤ I.mu u k}
  simp only [Set.mem_ofPred_eq] at h2
  rw [h2, volume_le _ (I.mu_nonneg u k) (I.mu_le_one u k), ENNReal.toReal_ofReal (I.mu_nonneg u k)]

/-- Hoeffding's lemma for one Bernoulli link: `E exp(θ(R − μ) − θ²/8) ≤ 1`. -/
theorem hoeff_link (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (θ * (rL I u k b - I.mu u k) - θ ^ 2 / 8)) ∂linkLaw U K ≤ 1 := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := linkLaw U K) (X := rL I u k) (a := 0) (b := 1)
    (meas_rL I u k).aemeasurable (Filter.Eventually.of_forall fun b => rL_mem I u k b)
  rw [integral_rL] at h
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
    have : ‖(1 : ℝ) - 0‖₊ = 1 := by simp
    rw [this]; norm_num
  rw [hc] at h
  have hm := h.mgf_le θ
  have hint : Integrable (fun b => Real.exp (θ * (rL I u k b - I.mu u k))) (linkLaw U K) :=
    h.integrable_exp_mul θ
  have hfun : (fun b => Real.exp (θ * (rL I u k b - I.mu u k) - θ ^ 2 / 8)) =
      fun b => Real.exp (-(θ ^ 2 / 8)) * Real.exp (θ * (rL I u k b - I.mu u k)) := by
    funext b; rw [← Real.exp_add]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [hfun]; exact hint.const_mul _)
    (Filter.Eventually.of_forall fun b => (Real.exp_pos _).le), hfun, integral_const_mul]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold mgf at hm
  push_cast at hm
  calc Real.exp (-(θ ^ 2 / 8)) * ∫ b, Real.exp (θ * (rL I u k b - I.mu u k)) ∂linkLaw U K
      ≤ Real.exp (-(θ ^ 2 / 8)) * Real.exp (1 / 4 * θ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; simp

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB
open scoped ENNReal

variable {U K : ℕ}

/-- A base point for the initial queue vector. -/
def q0 (U : ℕ) : Fin U → ℕ := fun _ => 0

/-- The history as a function of the seed sequence. -/
noncomputable def histS (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (y : ℕ → Seed U K) :
    Hist U K n :=
  A.hist I n (q0 U, y)

theorem hist_eq_histS (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (ω : Ω U K) :
    A.hist I n ω = histS A I n ω.2 :=
  hist_congr A I n ω (q0 U, ω.2) (fun _ _ _ => rfl)

theorem meas_histS (A : QUCBRule U K) (I : Instance U K) (n : ℕ) : Measurable (histS A I n) :=
  (meas_hist A I n).comp (measurable_const.prodMk measurable_id)

theorem histS_congr (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (y y' : ℕ → Seed U K)
    (h : ∀ i, i ≤ n → y i = y' i) : histS A I n y = histS A I n y' :=
  hist_congr A I n _ _ (fun i _ hi => h i hi)

/-- One slot of Q-UCB as a function of that slot's seed. -/
noncomputable def stepZ (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n)
    (z : Seed U K) : Matching U K × (Fin U → ℕ) :=
  A.step I n h (q0 U, fun _ => z)

theorem meas_stepZ (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) :
    Measurable (stepZ A I n h) :=
  (meas_step A I n h).comp (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id))

theorem histS_succ (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (y : ℕ → Seed U K) :
    histS A I (n + 1) y = Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (histS A I n y)
      (stepZ A I n (histS A I n y) (y (n + 1))) := by
  show A.hist I (n + 1) (q0 U, y) = _
  rw [hist_succ]
  rfl

/-- One-slot factorization: integrating a function of the history up to slot `n` and of the seed
of slot `n + 1`. -/
theorem factor_step [NeZero K] (n : ℕ) {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α]
    (Φ : (ℕ → Seed U K) → α) (hΦ : Measurable Φ)
    (hloc : ∀ y y' : ℕ → Seed U K, (∀ i, i ≤ n → y i = y' i) → Φ y = Φ y')
    (H : α → Seed U K → ℝ≥0∞) (hH : ∀ a, Measurable (H a)) :
    ∫⁻ y, H (Φ y) (y (n + 1)) ∂(μs U K) =
      ∫⁻ y, ∫⁻ z, H (Φ y) z ∂(seedLaw U K) ∂(μs U K) := by
  classical
  have hind : iIndepFun (fun (i : ℕ) (s : ℕ → Seed U K) => s i) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ => id) (fun _ => measurable_id)
  have hI := hind.indepFun_finset (Finset.range (n + 1)) {n + 1} (by simp)
    (fun i => measurable_pi_apply i)
  let z0 : Seed U K := (fun _ => 0, fun _ => 0, 0, ⟨0, Nat.pos_of_neZero K⟩)
  let ext : (Finset.range (n + 1) → Seed U K) → (ℕ → Seed U K) := fun v i =>
    if h : i ∈ Finset.range (n + 1) then v ⟨i, h⟩ else z0
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ Finset.range (n + 1)
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  let P1 : (ℕ → Seed U K) → (Finset.range (n + 1) → Seed U K) := fun y i => y i
  let P2 : (ℕ → Seed U K) → (({n + 1} : Finset ℕ) → Seed U K) := fun y i => y i
  have hP1 : Measurable P1 := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hP2 : Measurable P2 := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hΦP : ∀ y, Φ (ext (P1 y)) = Φ y := by
    intro y
    refine hloc _ _ (fun i hi => ?_)
    have : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp only [ext, P1, dif_pos this]
  let F : (Finset.range (n + 1) → Seed U K) × (({n + 1} : Finset ℕ) → Seed U K) → ℝ≥0∞ :=
    fun p => H (Φ (ext p.1)) (p.2 ⟨n + 1, by simp⟩)
  have hF : Measurable F := by
    have h1 : Measurable fun q : ((Finset.range (n + 1) → Seed U K) ×
        (({n + 1} : Finset ℕ) → Seed U K)) × α => H q.2 (q.1.2 ⟨n + 1, by simp⟩) :=
      measurable_from_prod_countable_left (fun a => (hH a).comp
        ((measurable_pi_apply (⟨n + 1, by simp⟩ : ({n + 1} : Finset ℕ))).comp measurable_snd))
    exact h1.comp (measurable_id.prodMk (hΦ.comp (hext.comp measurable_fst)))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hP1.aemeasurable hP2.aemeasurable).mp hI
  have hL : ∫⁻ y, H (Φ y) (y (n + 1)) ∂(μs U K) = ∫⁻ y, F (P1 y, P2 y) ∂(μs U K) := by
    congr 1; funext y; simp only [F, hΦP]; rfl
  have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw U K) (n + 1)
  rw [hL, ← lintegral_map hF (hP1.prodMk hP2), hmap, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' hP1]
  congr 1; funext y
  rw [lintegral_map (f := fun w => F (P1 y, w))
    (hF.comp (measurable_const.prodMk measurable_id)) hP2]
  simp only [F, hΦP, P2]
  rw [← hev.map_eq, lintegral_map (hH _) (measurable_pi_apply (n + 1))]

/-- The exponential supermartingale `exp(θ M_n − θ² N_n / 8)` of link `(u, k)` as a function of
the history. -/
noncomputable def zfun (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ) {n : ℕ}
    (h : Hist U K n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ * ((h.served u k : ℝ) - I.mu u k * h.count u k) -
    θ ^ 2 / 8 * h.count u k))

/-- The one-slot multiplier. -/
noncomputable def gfun (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ)
    {n : ℕ} (h : Hist U K n) (z : Seed U K) : ℝ≥0∞ :=
  if (stepZ A I n h z).1.1 u = k then
    ENNReal.ofReal (Real.exp (θ * (rL I u k z.2.1 - I.mu u k) - θ ^ 2 / 8)) else 1

theorem zfun_snoc (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ)
    {n : ℕ} (h : Hist U K n) (z : Seed U K) :
    zfun I u k θ (Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h (stepZ A I n h z)) =
      zfun I u k θ h * gfun A I u k θ h z := by
  unfold zfun gfun
  rw [count_snoc, served_snoc]
  split_ifs with hk
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hR : (((stepZ A I n h z).2 u : ℕ) : ℝ) = rL I u k z.2.1 := by
      show ((I.R u ((stepZ A I n h z).1.1 u) (n + 1) (q0 U, fun _ => z) : ℕ) : ℝ) = _
      rw [hk]; unfold Instance.R rL; split_ifs <;> simp
    push_cast
    rw [hR]
    congr 2
    ring
  · simp

theorem meas_gfun (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ)
    {n : ℕ} (h : Hist U K n) : Measurable (gfun A I u k θ h) := by
  unfold gfun
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((measurable_pi_apply u).comp (measurable_subtype_coe.comp
      (measurable_fst.comp (meas_stepZ A I n h)))) (measurableSet_singleton k)
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((meas_rL I u k).comp (measurable_fst.comp measurable_snd)).sub_const _).const_mul _
        |>.sub_const _))

/-- The matching of one slot only reads the explore coin and index. -/
theorem stepZ_fst (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) (z : Seed U K) :
    (stepZ A I n h z).1 = (if ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K (n + 1) then
      A.X z.2.2.2 else A.proj n h (A.sel n h)) := by
  unfold stepZ QUCBRule.step explore
  simp only
  split_ifs with h1 h2 h2 <;> simp_all

theorem lintegral_gfun_le [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (θ : ℝ) {n : ℕ} (h : Hist U K n) :
    ∫⁻ z, gfun A I u k θ h z ∂(seedLaw U K) ≤ 1 := by
  classical
  set κc : unitInterval × Fin K → Matching U K := fun c =>
    if ((c.1 : unitInterval) : ℝ) < exploreProb K (n + 1) then A.X c.2 else A.proj n h (A.sel n h)
  set g : (Fin U × Fin K → unitInterval) × (unitInterval × Fin K) → ℝ≥0∞ := fun bc =>
    if (κc bc.2).1 u = k then
      ENNReal.ofReal (Real.exp (θ * (rL I u k bc.1 - I.mu u k) - θ ^ 2 / 8)) else 1 with hg
  have hκc : Measurable κc := by
    refine Measurable.ite ?_ ((measurable_of_countable A.X).comp measurable_snd) measurable_const
    exact measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
  have hgm : Measurable g := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact ((measurable_pi_apply u).comp (measurable_subtype_coe.comp (hκc.comp measurable_snd)))
        (measurableSet_singleton k)
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((meas_rL I u k).comp measurable_fst).sub_const _).const_mul _ |>.sub_const _))
  have hpt : gfun A I u k θ h = fun z => g z.2 := by
    funext z
    unfold gfun
    rw [stepZ_fst]
  rw [hpt, seedLaw]
  have hsnd := Measure.map_snd_prod (μ := Measure.pi fun _ : Fin U => (volume : Measure unitInterval))
    (ν := (Measure.pi fun _ : Fin U × Fin K => (volume : Measure unitInterval)).prod
      ((volume : Measure unitInterval).prod (uniformFin K)))
  rw [← lintegral_map hgm measurable_snd, hsnd, measure_univ, one_smul,
    lintegral_prod_symm _ hgm.aemeasurable]
  calc ∫⁻ c, ∫⁻ b, g (b, c) ∂(Measure.pi fun _ : Fin U × Fin K => (volume : Measure unitInterval))
        ∂((volume : Measure unitInterval).prod (uniformFin K))
      ≤ ∫⁻ _c, 1 ∂((volume : Measure unitInterval).prod (uniformFin K)) := by
        apply lintegral_mono
        intro c
        by_cases hc : (κc c).1 u = k
        · simp only [hg, hc, if_true]
          exact hoeff_link I u k θ
        · simp only [hg, hc, if_false, lintegral_const, measure_univ, mul_one, le_refl]
    _ = 1 := by simp

/-- The exponential supermartingale has expectation at most one. -/
theorem lintegral_zfun_le [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (θ : ℝ) (n : ℕ) : ∫⁻ y, zfun I u k θ (histS A I n y) ∂(μs U K) ≤ 1 := by
  induction n with
  | zero =>
    have : ∀ y, zfun I u k θ (histS A I 0 y) = 1 := by
      intro y; unfold zfun Hist.count Hist.served; simp
    simp only [this, lintegral_const, measure_univ, mul_one, le_refl]
  | succ n ih =>
    have hrw : ∀ y, zfun I u k θ (histS A I (n + 1) y) =
        (fun (h : Hist U K n) (z : Seed U K) => zfun I u k θ h * gfun A I u k θ h z)
          (histS A I n y) (y (n + 1)) := by
      intro y; rw [histS_succ, zfun_snoc]
    simp_rw [hrw]
    rw [factor_step n (histS A I n) (meas_histS A I n)
      (fun y y' hy => histS_congr A I n y y' hy) _
      (fun h => (meas_gfun A I u k θ h).const_mul _)]
    calc ∫⁻ y, ∫⁻ z, zfun I u k θ (histS A I n y) * gfun A I u k θ (histS A I n y) z
          ∂(seedLaw U K) ∂(μs U K)
        = ∫⁻ y, zfun I u k θ (histS A I n y) *
            ∫⁻ z, gfun A I u k θ (histS A I n y) z ∂(seedLaw U K) ∂(μs U K) := by
          congr 1; funext y
          rw [lintegral_const_mul _ (meas_gfun A I u k θ _)]
      _ ≤ ∫⁻ y, zfun I u k θ (histS A I n y) * 1 ∂(μs U K) := by
          gcongr with y
          exact lintegral_gfun_le A I u k θ _
      _ ≤ 1 := by simpa using ih

theorem meas_zfun_histS (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (θ : ℝ)
    (n : ℕ) : Measurable fun y => zfun I u k θ (histS A I n y) :=
  (measurable_of_countable (fun h : Hist U K n => zfun I u k θ h)).comp (meas_histS A I n)

/-- Markov's inequality for the exponential supermartingale. -/
theorem adapt_tail [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (θ : ℝ) (n : ℕ) (c : ℝ) :
    I.P.real {ω : Ω U K | c ≤ θ * (((A.hist I n ω).served u k : ℝ) -
        I.mu u k * (A.hist I n ω).count u k) - θ ^ 2 / 8 * (A.hist I n ω).count u k} ≤
      Real.exp (-c) := by
  set T : Set (ℕ → Seed U K) := {y | ENNReal.ofReal (Real.exp c) ≤ zfun I u k θ (histS A I n y)}
  have hsub : {ω : Ω U K | c ≤ θ * (((A.hist I n ω).served u k : ℝ) -
        I.mu u k * (A.hist I n ω).count u k) - θ ^ 2 / 8 * (A.hist I n ω).count u k} ⊆
      {ω : Ω U K | ω.2 ∈ T} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, T] at hω ⊢
    rw [← hist_eq_histS]
    unfold zfun
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  have hT : μs U K T ≤ ENNReal.ofReal (Real.exp (-c)) := by
    have h1 := meas_ge_le_lintegral_div (μ := μs U K)
      (meas_zfun_histS A I u k θ n).aemeasurable
      (ε := ENNReal.ofReal (Real.exp c)) (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top
    refine h1.trans ?_
    calc (∫⁻ y, zfun I u k θ (histS A I n y) ∂(μs U K)) / ENNReal.ofReal (Real.exp c)
        ≤ 1 / ENNReal.ofReal (Real.exp c) := by
          gcongr; exact lintegral_zfun_le A I u k θ n
      _ = ENNReal.ofReal (Real.exp (-c)) := by
          rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
  calc I.P.real _ ≤ I.P.real {ω : Ω U K | ω.2 ∈ T} := measureReal_mono hsub
    _ ≤ (μs U K).real T := P_real_le_seed I T
    _ ≤ Real.exp (-c) := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hT

/-- Adaptive Hoeffding, upper deviation. -/
theorem adapt_upper [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (n s : ℕ) (hs : 0 < s) (x : ℝ) (hx : 0 ≤ x) :
    I.P.real {ω : Ω U K | (A.hist I n ω).count u k = s ∧
        x ≤ ((A.hist I n ω).served u k : ℝ) - I.mu u k * s} ≤ Real.exp (-(2 * x ^ 2 / s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine le_trans (measureReal_mono ?_) (adapt_tail A I u k (4 * x / s) n (2 * x ^ 2 / s))
  rintro ω ⟨h1, h2⟩
  simp only [Set.mem_ofPred_eq]
  rw [h1]
  have hθ : 0 ≤ 4 * x / s := by positivity
  have := mul_le_mul_of_nonneg_left h2 hθ
  have e : 4 * x / s * x - (4 * x / s) ^ 2 / 8 * s = 2 * x ^ 2 / s := by field_simp; ring
  linarith

/-- Adaptive Hoeffding, lower deviation. -/
theorem adapt_lower [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (n s : ℕ) (hs : 0 < s) (x : ℝ) (hx : 0 ≤ x) :
    I.P.real {ω : Ω U K | (A.hist I n ω).count u k = s ∧
        ((A.hist I n ω).served u k : ℝ) - I.mu u k * s ≤ -x} ≤ Real.exp (-(2 * x ^ 2 / s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine le_trans (measureReal_mono ?_) (adapt_tail A I u k (-(4 * x / s)) n (2 * x ^ 2 / s))
  rintro ω ⟨h1, h2⟩
  simp only [Set.mem_ofPred_eq]
  rw [h1]
  have hθ : 0 ≤ 4 * x / s := by positivity
  have := mul_le_mul_of_nonneg_left h2 hθ
  have e : 4 * x / s * x - (-(4 * x / s)) ^ 2 / 8 * s = 2 * x ^ 2 / s := by field_simp; ring
  nlinarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem exploreProb_nonneg (K l : ℕ) : 0 ≤ exploreProb K l :=
  le_min zero_le_one (by positivity)

theorem exploreProb_le_one (K l : ℕ) : exploreProb K l ≤ 1 := min_le_left _ _

/-- The explore indicator of slot `l` read from one seed. -/
noncomputable def eS (U K : ℕ) (l : ℕ) (z : Seed U K) : ℝ :=
  if ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l then 1 else 0

theorem explore_eq (l : ℕ) (ω : Ω U K) : (explore l ω : ℝ) = eS U K l (ω.2 l) := by
  unfold explore eS; split_ifs <;> simp

theorem meas_eS (l : ℕ) : Measurable (eS U K l) := by
  unfold eS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const

theorem eS_mem (l : ℕ) (z : Seed U K) : eS U K l z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold eS; split_ifs <;> simp

theorem volume_lt (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) < p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) < p} = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.le.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Ico, sub_zero]

theorem seed_explore_prob [NeZero K] (l : ℕ) :
    seedLaw U K {z | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      ENNReal.ofReal (exploreProb K l) := by
  have : {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      Set.univ ×ˢ (Set.univ ×ˢ ({y : unitInterval | (y : ℝ) < exploreProb K l} ×ˢ Set.univ)) := by
    ext z; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, measure_univ, one_mul, one_mul, mul_one,
    volume_lt _ (exploreProb_nonneg K l) (exploreProb_le_one K l)]

theorem integral_eS [NeZero K] (l : ℕ) :
    ∫ z, eS U K l z ∂(seedLaw U K) = exploreProb K l := by
  have hm : MeasurableSet {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} :=
    measurableSet_lt (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
  have : eS U K l = {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l}.indicator 1 := by
    funext z; unfold eS; split_ifs with h
    · rw [Set.indicator_of_mem (show z ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show z ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_explore_prob,
    ENNReal.toReal_ofReal (exploreProb_nonneg K l)]

theorem mgf_eS [NeZero K] (l : ℕ) (θ : ℝ) :
    mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ ≤
      Real.exp ((Real.exp θ - 1) * exploreProb K l) := by
  have hpt : ∀ z : Seed U K, Real.exp (θ * eS U K l z) = 1 + (Real.exp θ - 1) * eS U K l z := by
    intro z; unfold eS; split_ifs <;> simp
  have hint : Integrable (eS U K l) (seedLaw U K) :=
    Integrable.of_mem_Icc 0 1 (meas_eS l).aemeasurable (Filter.Eventually.of_forall (eS_mem l))
  have h1 : mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ =
      1 + (Real.exp θ - 1) * exploreProb K l := by
    unfold mgf
    rw [integral_coord (fun z => Real.exp (θ * eS U K l z))
      (Real.measurable_exp.comp ((meas_eS l).const_mul θ)) l]
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_eS]
    simp
  rw [h1]
  linarith [Real.add_one_le_exp ((Real.exp θ - 1) * exploreProb K l)]

/-- Chernoff bound for the number of explore slots in a finite set of slots, under the seed law. -/
theorem chernoff_explore_seed [NeZero K] (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    (μs U K).real {y | a ≤ ∑ l ∈ S, eS U K l (y l)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  set X : ℕ → (ℕ → Seed U K) → ℝ := fun l y => eS U K l (y l) with hX
  have hind : iIndepFun X (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun l => eS U K l)
      (fun l => meas_eS l)
  have hmeas : ∀ l, Measurable (X l) := fun l => (meas_eS l).comp (measurable_pi_apply l)
  have hsum : {y | a ≤ ∑ l ∈ S, eS U K l (y l)} = {y | a ≤ (∑ l ∈ S, X l) y} := by
    ext y; simp [hX, Finset.sum_apply]
  have hbdd : ∀ y, (∑ l ∈ S, X l) y ∈ Set.Icc (0 : ℝ) S.card := by
    intro y
    rw [Finset.sum_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => (eS_mem l (y l)).1
    · calc ∑ l ∈ S, X l y ≤ ∑ _l ∈ S, (1 : ℝ) := Finset.sum_le_sum fun l _ => (eS_mem l (y l)).2
        _ = S.card := by simp
  have hint : Integrable (fun y => Real.exp (θ * (∑ l ∈ S, X l) y)) (μs U K) := by
    refine Integrable.of_mem_Icc 0 (Real.exp (θ * S.card)) ?_ (Filter.Eventually.of_forall ?_)
    · have hm : Measurable (∑ l ∈ S, X l) := by
        rw [show (∑ l ∈ S, X l) = fun y => ∑ l ∈ S, X l y from by
          funext y; simp [Finset.sum_apply]]
        exact Finset.measurable_fun_sum S fun l _ => hmeas l
      exact (Real.measurable_exp.comp (hm.const_mul θ)).aemeasurable
    · intro y
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      exact mul_le_mul_of_nonneg_left (hbdd y).2 hθ
  have hch := measure_ge_le_exp_mul_mgf (μ := μs U K) (X := ∑ l ∈ S, X l) a hθ hint
  rw [hind.mgf_sum hmeas S] at hch
  have hprod : ∏ l ∈ S, mgf (X l) (μs U K) θ ≤
      ∏ l ∈ S, Real.exp ((Real.exp θ - 1) * exploreProb K l) :=
    Finset.prod_le_prod (fun l _ => mgf_nonneg) (fun l _ => mgf_eS l θ)
  rw [← Real.exp_sum] at hprod
  rw [hsum]
  calc (μs U K).real {y | a ≤ (∑ l ∈ S, X l) y}
      ≤ Real.exp (-θ * a) * ∏ l ∈ S, mgf (X l) (μs U K) θ := hch
    _ ≤ Real.exp (-θ * a) * Real.exp (∑ l ∈ S, (Real.exp θ - 1) * exploreProb K l) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
        rw [← Real.exp_add, Finset.mul_sum]

/-- Chernoff bound for explore counts under `I.P`. -/
theorem chernoff_explore [NeZero K] (I : Instance U K) (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  have hset : {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} =
      {ω : Ω U K | ω.2 ∈ {y | a ≤ ∑ l ∈ S, eS U K l (y l)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, explore_eq]
  rw [hset]
  exact (P_real_le_seed I _).trans (chernoff_explore_seed S a θ hθ)

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB
open scoped ENNReal

variable {U K : ℕ}

/-- Indicator that slot `j` explores with the explore matching of index `c`, read from one seed. -/
noncomputable def yS (U K : ℕ) (c : Fin K) (j : ℕ) (z : Seed U K) : ℝ :=
  if ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K j ∧ z.2.2.2 = c then 1 else 0

theorem meas_yS (c : Fin K) (j : ℕ) : Measurable (yS U K c j) := by
  unfold yS
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
  · exact (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton c)

theorem yS_mem (c : Fin K) (j : ℕ) (z : Seed U K) : yS U K c j z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold yS; split_ifs <;> simp

theorem uniformFin_single [NeZero K] (c : Fin K) : uniformFin K {c} = (K : ℝ≥0∞)⁻¹ := by
  unfold uniformFin
  rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem seed_yS_prob [NeZero K] (c : Fin K) (j : ℕ) :
    seedLaw U K {z | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K j ∧ z.2.2.2 = c} =
      ENNReal.ofReal (exploreProb K j) * (K : ℝ≥0∞)⁻¹ := by
  have : {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K j ∧ z.2.2.2 = c} =
      Set.univ ×ˢ (Set.univ ×ˢ ({y : unitInterval | (y : ℝ) < exploreProb K j} ×ˢ {c})) := by
    ext z; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, one_mul, one_mul,
    volume_lt _ (exploreProb_nonneg K j) (exploreProb_le_one K j), uniformFin_single]

theorem integral_yS [NeZero K] (c : Fin K) (j : ℕ) :
    ∫ z, yS U K c j z ∂(seedLaw U K) = exploreProb K j / K := by
  have hm : MeasurableSet {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K j ∧
      z.2.2.2 = c} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
    · exact (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton c)
  have : yS U K c j = {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K j ∧
      z.2.2.2 = c}.indicator 1 := by
    funext z; unfold yS; split_ifs with h
    · rw [Set.indicator_of_mem (show z ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show z ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_yS_prob, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exploreProb_nonneg K j), ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

theorem mgf_neg_yS [NeZero K] (c : Fin K) (j : ℕ) (θ : ℝ) :
    mgf (fun y : ℕ → Seed U K => -yS U K c j (y j)) (μs U K) θ ≤
      Real.exp ((Real.exp (-θ) - 1) * (exploreProb K j / K)) := by
  have hpt : ∀ z : Seed U K, Real.exp (θ * -yS U K c j z) = 1 + (Real.exp (-θ) - 1) * yS U K c j z := by
    intro z; unfold yS; split_ifs <;> simp
  have hint : Integrable (yS U K c j) (seedLaw U K) :=
    Integrable.of_mem_Icc 0 1 (meas_yS c j).aemeasurable (Filter.Eventually.of_forall (yS_mem c j))
  have h1 : mgf (fun y : ℕ → Seed U K => -yS U K c j (y j)) (μs U K) θ =
      1 + (Real.exp (-θ) - 1) * (exploreProb K j / K) := by
    unfold mgf
    rw [integral_coord (fun z => Real.exp (θ * -yS U K c j z))
      (Real.measurable_exp.comp (((meas_yS c j).neg).const_mul θ)) j]
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_yS]
    simp
  rw [h1]
  linarith [Real.add_one_le_exp ((Real.exp (-θ) - 1) * (exploreProb K j / K))]

/-- Chernoff lower tail for the number of slots exploring with matching `c`, under the seed law. -/
theorem chernoff_yS_seed [NeZero K] (c : Fin K) (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    (μs U K).real {y | ∑ j ∈ S, yS U K c j (y j) ≤ a} ≤
      Real.exp (θ * a - (1 - Real.exp (-θ)) * ∑ j ∈ S, exploreProb K j / K) := by
  set X : ℕ → (ℕ → Seed U K) → ℝ := fun j y => -yS U K c j (y j) with hX
  have hind : iIndepFun X (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun j z => -yS U K c j z)
      (fun j => (meas_yS c j).neg)
  have hmeas : ∀ j, Measurable (X j) := fun j => ((meas_yS c j).comp (measurable_pi_apply j)).neg
  have hsum : {y | ∑ j ∈ S, yS U K c j (y j) ≤ a} = {y | -a ≤ (∑ j ∈ S, X j) y} := by
    ext y; simp only [hX, Finset.sum_apply, Set.mem_ofPred_eq, Finset.sum_neg_distrib, neg_le_neg_iff]
  have hbdd : ∀ y, (∑ j ∈ S, X j) y ∈ Set.Icc (-(S.card : ℝ)) 0 := by
    intro y
    rw [Finset.sum_apply]
    constructor
    · calc -(S.card : ℝ) = ∑ _j ∈ S, (-1 : ℝ) := by simp
        _ ≤ ∑ j ∈ S, X j y := Finset.sum_le_sum fun j _ => by
            simp only [hX]; linarith [(yS_mem c j (y j)).2]
    · exact Finset.sum_nonpos fun j _ => by simp only [hX]; linarith [(yS_mem c j (y j)).1]
  have hint : Integrable (fun y => Real.exp (θ * (∑ j ∈ S, X j) y)) (μs U K) := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Filter.Eventually.of_forall ?_)
    · have hm : Measurable (∑ j ∈ S, X j) := by
        rw [show (∑ j ∈ S, X j) = fun y => ∑ j ∈ S, X j y from by
          funext y; simp [Finset.sum_apply]]
        exact Finset.measurable_fun_sum S fun j _ => hmeas j
      exact (Real.measurable_exp.comp (hm.const_mul θ)).aemeasurable
    · intro y
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hθ (hbdd y).2)
  have hch := measure_ge_le_exp_mul_mgf (μ := μs U K) (X := ∑ j ∈ S, X j) (-a) hθ hint
  rw [hind.mgf_sum hmeas S] at hch
  have hprod : ∏ j ∈ S, mgf (X j) (μs U K) θ ≤
      ∏ j ∈ S, Real.exp ((Real.exp (-θ) - 1) * (exploreProb K j / K)) :=
    Finset.prod_le_prod (fun j _ => mgf_nonneg) (fun j _ => mgf_neg_yS c j θ)
  rw [← Real.exp_sum] at hprod
  rw [hsum]
  calc (μs U K).real {y | -a ≤ (∑ j ∈ S, X j) y}
      ≤ Real.exp (-θ * -a) * ∏ j ∈ S, mgf (X j) (μs U K) θ := hch
    _ ≤ Real.exp (-θ * -a) * Real.exp (∑ j ∈ S, (Real.exp (-θ) - 1) * (exploreProb K j / K)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (θ * a - (1 - Real.exp (-θ)) * ∑ j ∈ S, exploreProb K j / K) := by
        rw [← Real.exp_add, ← Finset.mul_sum]; congr 1; ring

/-- The count of link `(u, k)` dominates the explore slots using a matching that covers it. -/
theorem count_ge_explore (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (c : Fin K)
    (hc : (A.X c).1 u = k) (n : ℕ) (ω : Ω U K) :
    ∑ j ∈ Finset.Icc 1 n, yS U K c j (ω.2 j) ≤ ((A.hist I n ω).count u k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), hist_succ, count_snoc]
    push_cast
    have : yS U K c (n + 1) (ω.2 (n + 1)) ≤
        (if (A.step I n (A.hist I n ω) ω).1.1 u = k then (1 : ℝ) else 0) := by
      unfold yS
      split_ifs with h1 h2 <;> try simp
      exfalso; apply h2
      unfold QUCBRule.step explore
      simp only [if_pos h1.1, if_true, h1.2, hc]
    linarith

/-- Chernoff lower tail for the number of samples of a link (event (6) of Lemma 11). -/
theorem count_lower_tail [NeZero K] (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K)
    (n : ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω : Ω U K | ((A.hist I n ω).count u k : ℝ) ≤ a} ≤
      Real.exp (θ * a - (1 - Real.exp (-θ)) * ∑ j ∈ Finset.Icc 1 n, exploreProb K j / K) := by
  obtain ⟨c, hc⟩ := A.covering u k
  have hsub : {ω : Ω U K | ((A.hist I n ω).count u k : ℝ) ≤ a} ⊆
      {ω : Ω U K | ω.2 ∈ {y | ∑ j ∈ Finset.Icc 1 n, yS U K c j (y j) ≤ a}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (count_ge_explore A I u k c hc n ω).trans hω
  exact (measureReal_mono hsub).trans ((P_real_le_seed I _).trans (chernoff_yS_seed c _ a θ hθ))

end QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (I : Instance U K) (A : QUCBRule U K) (u : Fin U)
    (k : Fin K) (n : ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω | ((A.hist I n ω).count u k : ℝ) ≤ a} ≤
      Real.exp (θ * a - (1 - Real.exp (-θ)) * ∑ j ∈ Finset.Icc 1 n, exploreProb K j / K) := by
  have : NeZero K := ⟨by have := k.2; omega⟩
  exact count_lower_tail A I u k n a θ hθ
