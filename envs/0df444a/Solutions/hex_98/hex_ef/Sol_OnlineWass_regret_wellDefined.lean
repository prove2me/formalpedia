-- Prove2me | solution 1 for OnlineWass.regret_wellDefined
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:42:22.354641+00:00
-- url     : https://prove2.me/submissions/9ff26f47-d043-4259-b316-e6164018c2d6

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd
import Definitions.hex_4b.hex_36.Def_OnlineWass_benchmarks

open MeasureTheory

namespace OnlineWassPortWellDef

open OnlineWass

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]
    intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

private lemma continuous_f_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    Continuous (fun z : M.X × Θ => M.f z.1.1 z.2) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_f θ) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.f y θ - M.f x θ| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.f y θ' - M.f y θ| < ε / 2 :=
    lt_of_le_of_lt (dist_f_g_le M hA hρ hy θ' θ).1 (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.f y θ' - M.f x θ| = |(M.f y θ' - M.f y θ) + (M.f y θ - M.f x θ)| := by ring_nf
    _ ≤ |M.f y θ' - M.f y θ| + |M.f y θ - M.f x θ| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i; simp only [price]; split_ifs
    · exact le_max_right _ _
    · exact ih i

private lemma measurable_f_pair {k m : ℕ} {Θ α : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MeasurableSpace α]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : α → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ a, x a ∈ M.X)
    {θ : α → Θ} (hθ_meas : Measurable θ) :
    Measurable (fun a => M.f (x a) (θ a)) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have hx' : Measurable (fun a => (⟨x a, hx_mem a⟩ : M.X)) := hx_meas.subtype_mk
  exact (continuous_f_comp M hA hρ).measurable.comp (hx'.prodMk hθ_meas)

private lemma measurable_g_pair {k m : ℕ} {Θ α : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MeasurableSpace α]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : α → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ a, x a ∈ M.X)
    {θ : α → Θ} (hθ_meas : Measurable θ) (i : Fin m) :
    Measurable (fun a => M.g (x a) (θ a) i) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have hx' : Measurable (fun a => (⟨x a, hx_mem a⟩ : M.X)) := hx_meas.subtype_mk
  exact (continuous_g_comp M hA hρ i).measurable.comp (hx'.prodMk hθ_meas)

private lemma measurable_price {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (t : ℕ) : Measurable (fun H : Fin T → Θ => price M sel γ H t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [price]
    split_ifs with ht
    · refine measurable_pi_lambda _ fun i => ?_
      have hsel_t : Measurable (fun H : Fin T → Θ => sel (price M sel γ H t) (H ⟨t, ht⟩)) :=
        hsel.measurable.comp (ih.prodMk (measurable_pi_apply (⟨t, ht⟩ : Fin T)))
      have hmem_t : ∀ H : Fin T → Θ, sel (price M sel γ H t) (H ⟨t, ht⟩) ∈ M.X := fun H =>
        hsel.mem _ (price_nonneg M sel γ H t) _
      have hg_t := measurable_g_pair M hA hρ hsel_t hmem_t (measurable_pi_apply ⟨t, ht⟩) i
      exact (((measurable_pi_apply i).comp ih).add
        (measurable_const.mul (hg_t.sub measurable_const))).max measurable_const
    · exact ih

private lemma measurable_virtualAction {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (t : Fin T) : Measurable (fun H : Fin T → Θ => virtualAction M sel γ H t) :=
  hsel.measurable.comp ((measurable_price M hA hρ γ sel hsel t).prodMk (measurable_pi_apply t))

private lemma measurable_budget {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (t : ℕ) : Measurable (fun H : Fin T → Θ => budget M sel γ c H t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [budget]
    split_ifs with ht
    · have hv_meas := measurable_virtualAction M hA hρ γ sel hsel ⟨t, ht⟩
      have hv_mem : ∀ H : Fin T → Θ, virtualAction M sel γ H ⟨t, ht⟩ ∈ M.X := fun H =>
        hsel.mem _ (price_nonneg M sel γ H t) _
      have hset : MeasurableSet {H : Fin T → Θ | ∀ j, M.g (virtualAction M sel γ H ⟨t, ht⟩) (H ⟨t, ht⟩) j ≤ budget M sel γ c H t j} := by
        have heq : {H : Fin T → Θ | ∀ j, M.g (virtualAction M sel γ H ⟨t, ht⟩) (H ⟨t, ht⟩) j ≤ budget M sel γ c H t j} =
            ⋂ j : Fin m, {H : Fin T → Θ | M.g (virtualAction M sel γ H ⟨t, ht⟩) (H ⟨t, ht⟩) j ≤ budget M sel γ c H t j} := by
          ext H; simp
        rw [heq]
        refine MeasurableSet.iInter fun j => ?_
        exact measurableSet_le
          (measurable_g_pair M hA hρ hv_meas hv_mem (measurable_pi_apply (⟨t, ht⟩ : Fin T)) j)
          ((measurable_pi_apply j).comp ih)
      have hadm_meas : Measurable (fun H : Fin T → Θ =>
          admit M (budget M sel γ c H t) (virtualAction M sel γ H ⟨t, ht⟩) (H ⟨t, ht⟩)) :=
        Measurable.ite hset hv_meas measurable_const
      have hadm_mem : ∀ H : Fin T → Θ,
          admit M (budget M sel γ c H t) (virtualAction M sel γ H ⟨t, ht⟩) (H ⟨t, ht⟩) ∈ M.X := fun H => by
        unfold admit; split_ifs
        · exact hv_mem H
        · exact hA.zero_mem
      refine measurable_pi_lambda _ fun i => ?_
      exact ((measurable_pi_apply i).comp ih).sub
        (measurable_g_pair M hA hρ hadm_meas hadm_mem (measurable_pi_apply (⟨t, ht⟩ : Fin T)) i)
    · exact ih

private lemma measurable_offlineValue {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (c : Fin m → ℝ) (hc : 0 ≤ c) :
    Measurable (fun H : Fin T → Θ => offlineValue M c H) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have : OpensMeasurableSpace (Fin T → Θ) := inferInstance
  -- Show `{H | a ≤ offlineValue M c H}` is closed for every `a : ℝ` (upper semicontinuity).
  refine measurable_of_Ici fun a => (IsClosed.measurableSet ?_)
  rw [← isSeqClosed_iff_isClosed]
  intro Hn H hHn htend
  have hcomp_prod : IsCompact (Set.univ.pi fun _ : Fin T => M.X) :=
    isCompact_univ_pi fun _ => hA.isCompact_X
  -- For each `n`, attain `offlineValue M c (Hn n)` at some feasible `xn n`.
  have hopt_n : ∀ n : ℕ, ∃ x : Fin T → Fin k → ℝ,
      (∀ t, x t ∈ M.X) ∧ (∀ i, ∑ t, M.g (x t) (Hn n t) i ≤ c i) ∧
      a ≤ ∑ t, M.f (x t) (Hn n t) := by
    intro n
    let F : Set (Fin T → Fin k → ℝ) :=
      (Set.univ.pi fun _ : Fin T => M.X) ∩
        ⋂ i : Fin m, {x | ∑ t, M.g (x t) (Hn n t) i ≤ c i}
    have hF_ne : F.Nonempty := by
      refine ⟨0, fun _ _ => hA.zero_mem, Set.mem_iInter.mpr fun i => ?_⟩
      simp [hA.g_zero]; exact hc i
    have hF_comp : IsCompact F := by
      have hcl : ∀ i : Fin m, IsClosed ((Set.univ.pi fun _ : Fin T => M.X) ∩
          {x : Fin T → Fin k → ℝ | ∑ t, M.g (x t) (Hn n t) i ≤ c i}) := fun i => by
        have hcont : ContinuousOn (fun x : Fin T → Fin k → ℝ => ∑ t, M.g (x t) (Hn n t) i)
            (Set.univ.pi fun _ : Fin T => M.X) :=
          continuousOn_finsetSum _ fun t _ =>
            (hA.continuousOn_g (Hn n t) i).comp (continuous_apply t).continuousOn (fun x hx => hx t (Set.mem_univ t))
        exact hcont.preimage_isClosed_of_isClosed hcomp_prod.isClosed isClosed_Iic
      have hF_eq : F = (Set.univ.pi fun _ : Fin T => M.X) ∩
          ⋂ i : Fin m, ((Set.univ.pi fun _ : Fin T => M.X) ∩
            {x : Fin T → Fin k → ℝ | ∑ t, M.g (x t) (Hn n t) i ≤ c i}) := by
        ext x; simp only [F, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => ⟨h1, h2 i⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun i => (h2 i).2⟩⟩
      rw [hF_eq]
      exact hcomp_prod.inter_right (isClosed_iInter hcl)
    have hcont_obj : ContinuousOn (fun x : Fin T → Fin k → ℝ => ∑ t, M.f (x t) (Hn n t)) F :=
      continuousOn_finsetSum _ fun t _ =>
        (hA.continuousOn_f (Hn n t)).comp (continuous_apply t).continuousOn
          (fun x hx => hx.1 t (Set.mem_univ t))
    obtain ⟨x₀, hx₀F, hx₀max⟩ := hF_comp.exists_isMaxOn hF_ne hcont_obj
    refine ⟨x₀, fun t => hx₀F.1 t (Set.mem_univ t), fun i => Set.mem_iInter.mp hx₀F.2 i, ?_⟩
    have hle : offlineValue M c (Hn n) ≤ ∑ t, M.f (x₀ t) (Hn n t) := by
      unfold offlineValue
      refine csSup_le ?_ ?_
      · exact ⟨_, 0, fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i, rfl⟩
      · rintro _ ⟨x, hxX, hxg, rfl⟩
        exact hx₀max ⟨fun t _ => hxX t, Set.mem_iInter.mpr hxg⟩
    exact le_trans (hHn n) hle
  choose xn hxn_mem hxn_g hxn_f using hopt_n
  obtain ⟨x, hx_prod, φ, hφ_mono, hx_tend⟩ :=
    hcomp_prod.tendsto_subseq (fun n t _ => hxn_mem n t)
  have hx_mem : ∀ t, x t ∈ M.X := fun t => hx_prod t (Set.mem_univ t)
  have hH_sub : Filter.Tendsto (fun n => Hn (φ n)) Filter.atTop (nhds H) :=
    htend.comp hφ_mono.tendsto_atTop
  have hpair_tend : ∀ t : Fin T,
      Filter.Tendsto (fun n => ((⟨xn (φ n) t, hxn_mem (φ n) t⟩ : M.X), Hn (φ n) t))
        Filter.atTop (nhds ((⟨x t, hx_mem t⟩ : M.X), H t)) := fun t => by
    refine Filter.Tendsto.prodMk_nhds ?_ ((continuous_apply t).continuousAt.tendsto.comp hH_sub)
    rw [tendsto_subtype_rng]
    exact (continuous_apply t).continuousAt.tendsto.comp hx_tend
  have hxg : ∀ i : Fin m, ∑ t, M.g (x t) (H t) i ≤ c i := fun i => by
    have hgtend : Filter.Tendsto (fun n => ∑ t, M.g (xn (φ n) t) (Hn (φ n) t) i)
        Filter.atTop (nhds (∑ t, M.g (x t) (H t) i)) :=
      tendsto_finsetSum _ fun t _ =>
        (continuous_g_comp M hA hρ i).continuousAt.tendsto.comp (hpair_tend t)
    exact le_of_tendsto hgtend (Filter.Eventually.of_forall fun n => hxn_g (φ n) i)
  have hxf : a ≤ ∑ t, M.f (x t) (H t) := by
    have hftend : Filter.Tendsto (fun n => ∑ t, M.f (xn (φ n) t) (Hn (φ n) t))
        Filter.atTop (nhds (∑ t, M.f (x t) (H t))) :=
      tendsto_finsetSum _ fun t _ =>
        (continuous_f_comp M hA hρ).continuousAt.tendsto.comp (hpair_tend t)
    exact ge_of_tendsto hftend (Filter.Eventually.of_forall fun n => hxn_f (φ n))
  have hbdd : BddAbove {v | ∃ y : Fin T → Fin k → ℝ, (∀ t, y t ∈ M.X) ∧
      (∀ i, ∑ t, M.g (y t) (H t) i ≤ c i) ∧ v = ∑ t, M.f (y t) (H t)} := by
    refine ⟨(T : ℝ), ?_⟩
    rintro _ ⟨y, hyX, _, rfl⟩
    calc ∑ t : Fin T, M.f (y t) (H t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le (y t) (hyX t) (H t))).2
      _ = (T : ℝ) := by simp
  exact hxf.trans (le_csSup hbdd ⟨x, hx_mem, hxg, rfl⟩)

end OnlineWassPortWellDef

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (_hT : 0 < T)
    (c : Fin m → ℝ) (hc : 0 ≤ c) (γ : Fin T → Fin m → ℝ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    Integrable (fun H => offlineValue M c H) (Measure.pi P) ∧
      Integrable (fun H => onlineReward M sel γ c H) (Measure.pi P) ∧
      Integrable (fun H => virtualReward M sel γ H) (Measure.pi P) ∧
      Integrable (fun H => overshoot M sel γ c H) (Measure.pi P) := by
  have hv_meas := OnlineWassPortWellDef.measurable_virtualAction M hA hρ γ sel hsel
  have hv_mem : ∀ H (t : Fin T), virtualAction M sel γ H t ∈ M.X := fun H t =>
    hsel.mem _ (OnlineWassPortWellDef.price_nonneg M sel γ H t) _
  have hb_meas := OnlineWassPortWellDef.measurable_budget M hA hρ c γ sel hsel
  have ha_meas : ∀ t : Fin T, Measurable (fun H : Fin T → Θ => action M sel γ c H t) := fun t => by
    unfold action admit
    have hset : MeasurableSet {H : Fin T → Θ | ∀ j, M.g (virtualAction M sel γ H t) (H t) j ≤ budget M sel γ c H t j} := by
      have heq : {H : Fin T → Θ | ∀ j, M.g (virtualAction M sel γ H t) (H t) j ≤ budget M sel γ c H t j} =
          ⋂ j : Fin m, {H : Fin T → Θ | M.g (virtualAction M sel γ H t) (H t) j ≤ budget M sel γ c H t j} := by
        ext H; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (OnlineWassPortWellDef.measurable_g_pair M hA hρ (hv_meas t) (fun H => hv_mem H t) (measurable_pi_apply t) j)
        ((measurable_pi_apply j).comp (hb_meas t))
    exact Measurable.ite hset (hv_meas t) measurable_const
  have ha_mem : ∀ H (t : Fin T), action M sel γ c H t ∈ M.X := fun H t => by
    unfold action admit; split_ifs
    · exact hv_mem H t
    · exact hA.zero_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- offlineValue
    refine Integrable.of_bound
      (OnlineWassPortWellDef.measurable_offlineValue M hA hρ c hc).aestronglyMeasurable (T : ℝ)
      (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hbdd : BddAbove {v | ∃ y : Fin T → Fin k → ℝ, (∀ t, y t ∈ M.X) ∧
        (∀ i, ∑ t, M.g (y t) (H t) i ≤ c i) ∧ v = ∑ t, M.f (y t) (H t)} := by
      refine ⟨(T : ℝ), ?_⟩
      rintro _ ⟨y, hyX, _, rfl⟩
      calc ∑ t : Fin T, M.f (y t) (H t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le (y t) (hyX t) (H t))).2
        _ = (T : ℝ) := by simp
    constructor
    · have h0 : ∑ t : Fin T, M.f 0 (H t) ≤ offlineValue M c H :=
        le_csSup hbdd ⟨0, fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i, rfl⟩
      have hlo : -(T : ℝ) ≤ ∑ t : Fin T, M.f 0 (H t) := by
        calc -(T : ℝ) = ∑ _t : Fin T, (-1 : ℝ) := by simp
          _ ≤ ∑ t : Fin T, M.f 0 (H t) :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le 0 hA.zero_mem (H t))).1
      linarith
    · unfold offlineValue
      refine csSup_le ⟨_, 0, fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i, rfl⟩ ?_
      rintro _ ⟨y, hyX, _, rfl⟩
      calc ∑ t : Fin T, M.f (y t) (H t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le (y t) (hyX t) (H t))).2
        _ = (T : ℝ) := by simp
  · -- onlineReward
    unfold onlineReward
    refine integrable_finsetSum _ fun t _ => Integrable.of_bound
      (OnlineWassPortWellDef.measurable_f_pair M hA hρ (ha_meas t) (fun H => ha_mem H t) (measurable_pi_apply t)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun H => by
        rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (ha_mem H t) _)
  · -- virtualReward
    unfold virtualReward
    refine integrable_finsetSum _ fun t _ => Integrable.of_bound
      (OnlineWassPortWellDef.measurable_f_pair M hA hρ (hv_meas t) (fun H => hv_mem H t) (measurable_pi_apply t)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun H => by
        rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (hv_mem H t) _)
  · -- overshoot
    unfold overshoot
    refine integrable_finsetSum _ fun i _ => ?_
    have hmeas_i : Measurable (fun H : Fin T → Θ =>
        max (∑ t : Fin T, M.g (virtualAction M sel γ H t) (H t) i - (c i - 1)) 0) :=
      ((Finset.measurable_sum _ fun t _ =>
        OnlineWassPortWellDef.measurable_g_pair M hA hρ (hv_meas t) (fun H => hv_mem H t) (measurable_pi_apply t) i).sub
        measurable_const).max measurable_const
    refine Integrable.of_bound hmeas_i.aestronglyMeasurable ((T : ℝ) + 1)
      (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have hsum : ∑ t : Fin T, M.g (virtualAction M sel γ H t) (H t) i ≤ (T : ℝ) := by
      calc ∑ t : Fin T, M.g (virtualAction M sel γ H t) (H t) i ≤ ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => hA.g_le_one _ (hv_mem H t) _ i
        _ = (T : ℝ) := by simp
    have hci : 0 ≤ c i := hc i
    linarith
