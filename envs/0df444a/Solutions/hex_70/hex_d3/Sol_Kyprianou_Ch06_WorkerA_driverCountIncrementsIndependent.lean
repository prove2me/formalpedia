-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.driverCountIncrementsIndependent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:18:53.365132+00:00
-- url     : https://prove2.me/submissions/9fbe094e-cb95-45c3-893c-774bd8ea3568

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Theorems.hex_db.hex_7c.Thm_AvramDividend_Classical_avram_a06_positive_future_count_factor_from_ae_history
import Theorems.hex_51.hex_83.Thm_AvramDividend_Classical_avram_a06_zero_future_factor_from_ae_history
import Theorems.hex_7a.hex_96.Thm_AvramDividend_Classical_avram_a06_generic_finite_nat_atomic_chain_product
import Theorems.hex_f6.hex_aa.Thm_AvramDividend_Classical_avram_a06_generic_nat_family_independent_of_atomic_product
import Theorems.hex_00.hex_0d.Thm_AvramDividend_Classical_avram_a06_random_disjoint_iid_mark_sums_independent
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_5f.hex_f8.Thm_Kyprianou_Ch01_compoundDriver_toFoundations
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Scaling an exponential variable of rate `r` by `r` gives a unit exponential. -/
theorem cpIncr_aux_expMeasure_map_mul (r : ℝ) (hr : 0 < r) :
    (expMeasure r).map (fun x => r * x) = expMeasure 1 := by
  have h1 := isProbabilityMeasure_expMeasure hr
  have h2 := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 from one_pos)
  have hmeas : Measurable (fun x : ℝ => r * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure ((expMeasure r).map (fun x => r * x)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun x : ℝ => r * x) ⁻¹' Iic a = Iic (a / r) := by
    ext x; simp [le_div_iff₀ hr, mul_comm]
  rw [hpre, ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq hr, cdf_expMeasure_eq one_pos]
  congr 1
  by_cases ha : 0 ≤ a
  · rw [if_pos (div_nonneg ha hr.le), if_pos ha]
    congr 2
    field_simp
  · rw [if_neg (fun h => ha (by
      have := mul_nonneg h hr.le; rwa [div_mul_cancel₀ _ hr.ne'] at this)), if_neg ha]

/-- Jump counts are measurable in any σ-algebra in which the interarrivals are. -/
theorem cpIncr_aux_jumpCount_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    (τ : ℕ → Ω → ℝ) (hτ : ∀ n, Measurable[m] (τ n)) (u : ℝ) :
    Measurable[m] (fun ω => LevyFoundations.jumpCount
      (fun n => LevyFoundations.arrival τ n ω) u) := by
  classical
  have hT : ∀ n, Measurable[m] (fun ω => LevyFoundations.arrival τ n ω) := fun n =>
    Finset.measurable_sum _ (fun i _ => hτ i)
  refine @measurable_to_countable' ℕ Ω _ _ m _ (fun n => ?_)
  have hiff : ∀ ω, LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) u = n ↔
      ((u < LevyFoundations.arrival τ n ω ∧ ∀ k < n, LevyFoundations.arrival τ k ω ≤ u) ∨
        (n = 0 ∧ ∀ k, LevyFoundations.arrival τ k ω ≤ u)) := by
    intro ω
    set T := fun n => LevyFoundations.arrival τ n ω
    show sInf {k | u < T k} = n ↔ _
    by_cases hne : ({k | u < T k} : Set ℕ).Nonempty
    · have hmem := Nat.sInf_mem hne
      constructor
      · intro h
        left
        refine ⟨h ▸ hmem, fun k hk => ?_⟩
        by_contra hc
        have := Nat.sInf_le (show k ∈ {k | u < T k} from lt_of_not_ge hc)
        omega
      · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
        · apply le_antisymm (Nat.sInf_le h1)
          by_contra hc
          push Not at hc
          exact absurd (h2 _ hc) (not_le.mpr hmem)
        · obtain ⟨k, hk⟩ := hne
          exact absurd (h2 k) (not_le.mpr hk)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty]
      have hall : ∀ k, T k ≤ u := by
        intro k
        by_contra hc
        have : k ∈ ({k | u < T k} : Set ℕ) := lt_of_not_ge hc
        rw [hne] at this
        exact this
      constructor
      · intro h; right; exact ⟨h.symm, hall⟩
      · rintro (⟨h1, -⟩ | ⟨h0, -⟩)
        · exact absurd (hall n) (not_le.mpr h1)
        · exact h0.symm
  have : (fun ω => LevyFoundations.jumpCount
      (fun n => LevyFoundations.arrival τ n ω) u) ⁻¹' {n} =
      ({ω | u < LevyFoundations.arrival τ n ω} ∩
        ⋂ k ∈ Finset.range n, {ω | LevyFoundations.arrival τ k ω ≤ u}) ∪
      ({ω | n = 0} ∩ ⋂ k, {ω | LevyFoundations.arrival τ k ω ≤ u}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range]
    rfl
  rw [this]
  exact MeasurableSet.union (MeasurableSet.inter (measurableSet_lt measurable_const
    (hT n)) (Finset.measurableSet_biInter _ fun k _ =>
      measurableSet_le (hT k) measurable_const))
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun k =>
      measurableSet_le (hT k) measurable_const))

/-- Almost surely the arrival times are strictly increasing and divergent, and the jump
count is characterised by `n < N_t ↔ T_n ≤ t`. -/
theorem cpIncr_aux_threshold_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (arrival claims : ℕ → Ω → ℝ) (rate : ℝ≥0) (hrate : 0 < rate)
    (F : Measure ℝ) (hd : LevyFoundations.IsCompoundPoissonDriver arrival claims rate F P) :
    ∀ᵐ ω ∂P, ∀ (u : ℝ) (k : ℕ),
      k < LevyFoundations.jumpCount (fun n => LevyFoundations.arrival arrival n ω) u ↔
        LevyFoundations.arrival arrival k ω ≤ u := by
  filter_upwards [levy_foundations_compoundDriverArrivalStrictMono hd hrate,
    levy_foundations_compoundDriverArrivalDiverges hd hrate] with ω hmono hdiv u k
  exact levy_foundations_jumpCountLtIff _ hmono hdiv k u

/-- Count increments of a compound Poisson driver over a monotone grid are independent. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (arrival claims : ℕ → Ω → ℝ)
    (rate : ℝ≥0) (hrate : 0 < rate) (F : Measure ℝ)
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival claims rate F P)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω =>
      LevyFoundations.jumpCount (fun k => LevyFoundations.arrival arrival k ω)
          (t i.succ : ℝ) -
        LevyFoundations.jumpCount (fun k => LevyFoundations.arrival arrival k ω)
          (t i.castSucc : ℝ)) P := by
  classical
  set r : ℝ := (rate : ℝ) with hrdef
  have hr : 0 < r := by simpa [r] using hrate
  set jc : ℝ → Ω → ℕ := fun u ω =>
    LevyFoundations.jumpCount (fun k => LevyFoundations.arrival arrival k ω) u with hjc
  have hjcm : ∀ u, Measurable (jc u) := fun u =>
    cpIncr_aux_jumpCount_measurable _ arrival hd.measurable_interarrival u
  -- rescaled unit-rate clock
  set τ' : ℕ → Ω → ℝ := fun i ω => r * arrival i ω with hτ'
  have hτ'm : ∀ i, Measurable (τ' i) := fun i =>
    measurable_const.mul (hd.measurable_interarrival i)
  have hiid : iIndepFun τ' P :=
    (hd.indep.precomp Sum.inl_injective).comp (fun _ x => r * x)
      (fun _ => measurable_const.mul measurable_id)
  have hExp : ∀ i, HasLaw (τ' i) (expMeasure 1) P := by
    intro i
    have hY : HasLaw (fun x : ℝ => r * x) (expMeasure 1) (expMeasure r) :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, cpIncr_aux_expMeasure_map_mul r hr⟩
    exact hY.comp (hd.law_interarrival i)
  set N : Ω → ℝ → ℕ := fun ω u => jc (u / r) ω with hN
  have hNjc : ∀ ω (a : ℝ), N ω (r * a) = jc a ω := by
    intro ω a
    simp only [hN, mul_div_cancel_left₀ a hr.ne']
  have hThr : ∀ᵐ ω ∂P, ∀ u k,
      k < N ω u ↔ (∑ i ∈ Finset.range (k + 1), τ' i ω) ≤ u := by
    filter_upwards [cpIncr_aux_threshold_ae P arrival claims rate hrate F hd] with ω hω u k
    rw [hω, le_div_iff₀ hr]
    simp only [τ', LevyFoundations.arrival, Finset.sum_mul, mul_comm r]
  set Z : Fin n → Ω → ℕ := fun i ω => jc (t i.succ) ω - jc (t i.castSucc) ω with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((hjcm _).prodMk (hjcm _))
  -- the step factorisation
  have hStep : ∀ (j : Fin n) (v : Fin n → ℕ) (k : ℕ),
      P {ω | (∀ i : Fin n, i < j → Z i ω = v i) ∧ Z j ω = k} =
        P {ω | ∀ i : Fin n, i < j → Z i ω = v i} * P {ω | Z j ω = k} := by
    intro j v k
    set clock : ℝ := r * (t j.castSucc : ℝ) with hclock
    have hclock0 : 0 ≤ clock := mul_nonneg hr.le (t j.castSucc).2
    set dt : ℝ := r * ((t j.succ : ℝ) - t j.castSucc) with hdt
    have hmono : (t j.castSucc : ℝ) ≤ t j.succ := by
      exact_mod_cast ht (Fin.castSucc_le_succ j)
    have hdt0 : 0 ≤ dt := mul_nonneg hr.le (by linarith)
    have hZj : ∀ ω, Z j ω = N ω (clock + dt) - N ω clock := by
      intro ω
      have : clock + dt = r * (t j.succ : ℝ) := by rw [hclock, hdt]; ring
      rw [this, hNjc, hNjc]
    have hmem : ∀ i : Fin n, i < j → ∀ a : Fin (n + 1), a ≤ i.succ →
        r * (t a : ℝ) ∈ Set.Iic clock := by
      intro i hi a ha
      have h1 : a ≤ j.castSucc := ha.trans (Fin.succ_le_castSucc_iff.mpr hi)
      have h2 : (t a : ℝ) ≤ t j.castSucc := by exact_mod_cast ht h1
      exact mul_le_mul_of_nonneg_left h2 hr.le
    set G : Set (Set.Iic clock → ℕ) := {f | ∀ (i : Fin n) (hi : i < j),
      f ⟨r * t i.succ, hmem i hi _ le_rfl⟩ -
        f ⟨r * t i.castSucc, hmem i hi _ (Fin.castSucc_le_succ i)⟩ = v i} with hG
    have hGm : MeasurableSet G := by
      have : G = ⋂ (i : Fin n), ⋂ (hi : i < j), {f : Set.Iic clock → ℕ |
          f ⟨r * t i.succ, hmem i hi _ le_rfl⟩ -
            f ⟨r * t i.castSucc, hmem i hi _ (Fin.castSucc_le_succ i)⟩ = v i} := by
        ext f; simp [hG]
      rw [this]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
      have hpair : Measurable (fun f : Set.Iic clock → ℕ =>
          (f ⟨r * t i.succ, hmem i hi _ le_rfl⟩,
            f ⟨r * t i.castSucc, hmem i hi _ (Fin.castSucc_le_succ i)⟩)) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hmf : Measurable (fun f : Set.Iic clock → ℕ =>
          f ⟨r * t i.succ, hmem i hi _ le_rfl⟩ -
            f ⟨r * t i.castSucc, hmem i hi _ (Fin.castSucc_le_succ i)⟩) :=
        (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp hpair
      exact hmf (measurableSet_singleton (v i))
    set H : Set Ω := {ω | ∀ i : Fin n, i < j → Z i ω = v i} with hH
    have hHG : H = (fun ω (s : Set.Iic clock) => N ω (s : ℝ)) ⁻¹' G := by
      ext ω
      simp only [hH, hG, Set.mem_ofPred_eq, Set.mem_preimage, hNjc, hZ]
    have hHpast : MeasurableSet[MeasurableSpace.comap
        (fun ω : Ω => fun s : Set.Iic clock => N ω (s : ℝ))
        (inferInstance : MeasurableSpace (Set.Iic clock → ℕ))] H := ⟨G, hGm, hHG.symm⟩
    have hHm : MeasurableSet H := by
      have : H = ⋂ (i : Fin n), ⋂ (_ : i < j), (Z i) ⁻¹' {v i} := by
        ext ω; simp [hH]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        hZm i (measurableSet_singleton _)
    have hNc : Measurable (fun ω => N ω clock) := hjcm _
    have hset : ∀ (A : Set Ω) (k : ℕ), {ω | ω ∈ A ∧ N ω (clock + dt) - N ω clock = k} =
        {ω | ω ∈ A ∧ Z j ω = k} := by
      intro A k; ext ω; simp [hZj]
    rcases k with _ | k
    · have h1 := AvramDividend.Classical.avram_a06_zero_future_factor_from_ae_history τ' hτ'm
        hiid hExp N hThr clock hclock0 hNc H hHm hHpast dt hdt0
      have h2 := AvramDividend.Classical.avram_a06_zero_future_factor_from_ae_history τ' hτ'm
        hiid hExp N hThr clock hclock0 hNc Set.univ MeasurableSet.univ
        MeasurableSet.univ dt hdt0
      rw [hset] at h1 h2
      simp only [Set.mem_univ, true_and, measure_univ, one_mul] at h2
      rw [h2]
      simpa [hH] using h1
    · have h1 := AvramDividend.Classical.avram_a06_positive_future_count_factor_from_ae_history
        τ' hτ'm hiid hExp N hThr clock hclock0 hNc H hHm hHpast dt hdt0 (k + 1) (Nat.succ_pos k)
      rw [hset, show {ω | N ω (clock + dt) - N ω clock = k + 1} = {ω | Z j ω = k + 1} by
        ext ω; simp [hZj]] at h1
      simpa [hH] using h1
  have hAtoms := AvramDividend.Classical.avram_a06_generic_finite_nat_atomic_chain_product
    P n Z hStep
  exact AvramDividend.Classical.avram_a06_generic_nat_family_independent_of_atomic_product
    P n Z hZm hAtoms

