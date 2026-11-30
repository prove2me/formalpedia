-- Prove2me | solution 1 for EthierKurtz.cadlag_coupling_of_fdd_and_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:35.396618+00:00
-- url     : https://prove2.me/submissions/e1831426-0365-410f-a91a-a0502c14fb8c

import Theorems.hex_9a.hex_27.Thm_ManyServerQED_Scheduling_functional_coupling_from_fdd_and_interval_modulus
import Theorems.hex_0b.hex_40.Thm_ManyServerQED_Scheduling_continuous_limit_can_be_realized_on_a_path_coupling
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.Taux
open BellWilliams2001.ThresholdPolicy

variable {E : Type*} [NormedAddCommGroup E]

lemma exists_lt_iff_rat {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    (∃ t, t ≤ T ∧ c < g (y t)) ↔
      (c < g (y T) ∨ ∃ q : ℚ, (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)) := by
  constructor
  · rintro ⟨t, htT, ht⟩
    rcases eq_or_lt_of_le htT with h | h
    · exact Or.inl (h ▸ ht)
    · right
      have hc : ContinuousWithinAt (fun u => g (y u)) (Set.Ici t) t :=
        hg.continuousAt.comp_continuousWithinAt (hy t)
      have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, c < g (y u) :=
        hc.eventually (isOpen_Ioi.mem_nhds ht)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hlt : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) := by
        apply lt_min (by linarith) (by exact_mod_cast h)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
      refine ⟨q, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact le_trans hq2.le (min_le_right _ _)
      · apply hδ'
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0,
            abs_of_nonneg (by linarith)]
          linarith [min_le_left ((t : ℝ) + δ) (T : ℝ)]
        · show t ≤ (q : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨T, le_rfl, h⟩
    · exact ⟨_, hq, h⟩

variable {d : ℕ}

abbrev CPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}
abbrev DPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
  ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}

lemma measurable_snd_val (n : ℕ) :
    Measurable (fun z : CPath d × (ℕ → DPath d) => (z.2 n).val) :=
  measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)

lemma measurable_fst_val : Measurable (fun z : CPath d × (ℕ → DPath d) => z.1.val) :=
  measurable_subtype_coe.comp measurable_fst

noncomputable abbrev ee (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

lemma norm_ee_le (x : EuclideanSpace ℝ (Fin d)) : ‖ee d x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa using PiLp.norm_apply_le x i

lemma norm_symm_le (y : Fin d → ℝ) : ‖(ee d).symm y‖ ≤ ∑ i, |y i| := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∀ i, ‖((ee d).symm y) i‖ = |y i| := fun i => by simp
  simp only [h1, sq_abs]
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |y i|)
    (fun i _ => abs_nonneg _)
  simpa [sq_abs] using this

lemma map_val_inj {α : Type*} [MeasurableSpace α] {p : α → Prop} {μ ν : Measure (Subtype p)}
    (h : μ.map Subtype.val = ν.map Subtype.val) : μ = ν := by
  ext S hS
  rcases hS with ⟨S', hS', rfl⟩
  rw [← Measure.map_apply measurable_subtype_coe hS', h,
    Measure.map_apply measurable_subtype_coe hS']

lemma cadlag_of_real {y : ℝ → Fin d → ℝ} (hy : ∀ i, IsCadlag (fun t => y t i)) :
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => (ee d).symm (y s)) (Set.Ici t) t) ∧
    ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto (fun s : ℝ≥0 => (ee d).symm (y s)) (𝓝[<] t) (𝓝 v) := by
  constructor
  · intro t
    have h1 : ContinuousWithinAt y (Set.Ici (t : ℝ)) t :=
      continuousWithinAt_pi.2 fun i => (hy i).1 t t.2
    have h2 : ContinuousWithinAt (fun s : ℝ≥0 => y s) (Set.Ici t) t :=
      ContinuousWithinAt.comp (f := fun s : ℝ≥0 => (s : ℝ)) (g := y) h1
        NNReal.continuous_coe.continuousWithinAt
        (fun s (hs : t ≤ s) => (NNReal.coe_le_coe.2 hs : (t : ℝ) ≤ s))
    exact (ee d).symm.continuous.continuousAt.comp_continuousWithinAt h2
  · intro t ht
    have ht' : (0 : ℝ) < t := ht
    choose l hl using fun i => (hy i).2 t ht'
    have h1 : Tendsto y (𝓝[<] (t : ℝ)) (𝓝 l) := tendsto_pi_nhds.2 hl
    have hc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s (hs : s < t) => (NNReal.coe_lt_coe.2 hs)⟩
    exact ⟨(ee d).symm l, (((ee d).symm.continuous.tendsto l).comp (h1.comp hc))⟩

lemma cont_of_real {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Ici 0)) :
    Continuous (fun s : ℝ≥0 => (ee d).symm (v s)) :=
  (ee d).symm.continuous.comp (hv.comp_continuous NNReal.continuous_coe
    (fun s => Set.mem_Ici.2 s.2))

lemma pt_bound {f g : ℝ → Fin d → ℝ} {T c : ℝ} (hc : 0 < c)
    (h : supDist f g T < ENNReal.ofReal c) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) :
    ‖(ee d).symm (f t) - (ee d).symm (g t)‖ < c := by
  have h1 : ENNReal.ofReal (∑ i, |f t i - g t i|) ≤ supDist f g T := by
    unfold supDist
    exact le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Set.Icc 0 T) =>
      ENNReal.ofReal (∑ i, |f s i - g s i|)) (t : ℝ) ⟨t.2, ht⟩
  have h2 : ∑ i, |f t i - g t i| < c :=
    (ENNReal.ofReal_lt_ofReal_iff hc).1 (lt_of_le_of_lt h1 h)
  rw [← map_sub]
  refine lt_of_le_of_lt (norm_symm_le _) ?_
  simpa using h2

noncomputable def gfun (n : ℕ) (t : ℝ≥0) (z : CPath d × (ℕ → DPath d)) : ℝ :=
  ‖(z.2 n).val t - z.1.val t‖

lemma measurable_gfun (n : ℕ) (t : ℝ≥0) : Measurable (gfun (d := d) n t) :=
  (((measurable_pi_apply t).comp (measurable_snd_val n)).sub
    ((measurable_pi_apply t).comp measurable_fst_val)).norm

theorem transfer {Λ : Type*} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℕ → Λ → ℝ → Fin d → ℝ) (v : Λ → ℝ → Fin d → ℝ)
    (hY : ∀ n ω i, IsCadlag (fun t => Y n ω t i))
    (hYm : ∀ n, AEMeasurable (fun ω (t : ℝ≥0) => Y n ω t) Q)
    (hv : ∀ ω, ContinuousOn (v ω) (Set.Ici (0 : ℝ)))
    (hvm : ∀ t : ℝ≥0, Measurable (fun ω => v ω t))
    (hconv : ∀ᵐ ω ∂Q, ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun n => supDist (Y n ω) (v ω) T) atTop (𝓝 0)) :
    ∃ Q' : Measure (CPath d × (ℕ → DPath d)), IsProbabilityMeasure Q' ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q' =
        Measure.map (fun f (t : ℝ≥0) => (ee d).symm (f t))
          (Measure.map (fun ω (t : ℝ≥0) => Y n ω t) Q)) ∧
      Measure.map (fun z => z.1.val) Q' =
        Measure.map (fun f (t : ℝ≥0) => (ee d).symm (f t))
          (Measure.map (fun ω (t : ℝ≥0) => v ω t) Q) ∧
      (∀ᵐ z ∂Q', ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by
  set Φ : (ℝ≥0 → Fin d → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f t => (ee d).symm (f t) with hΦ
  have hΦm : Measurable Φ := measurable_pi_lambda _ fun t =>
    (ee d).symm.continuous.measurable.comp (measurable_pi_apply t)
  let F : Λ → CPath d × (ℕ → DPath d) := fun ω =>
    (⟨fun t => (ee d).symm (v ω t), cont_of_real (hv ω)⟩,
     fun n => ⟨fun t => (ee d).symm (Y n ω t), cadlag_of_real (hY n ω)⟩)
  have hF1 : Measurable (fun ω => (F ω).1) := by
    refine Measurable.subtype_mk ?_
    exact measurable_pi_lambda _ fun t => (ee d).symm.continuous.measurable.comp (hvm t)
  have hF2 : AEMeasurable (fun ω => (F ω).2) Q := by
    refine aemeasurable_pi_lambda _ fun n => ?_
    exact AEMeasurable.subtype_mk (f := fun ω => Φ (fun t : ℝ≥0 => Y n ω t))
      (hΦm.comp_aemeasurable (hYm n))
  have hF : AEMeasurable F Q := hF1.aemeasurable.prodMk hF2
  refine ⟨Q.map F, Measure.isProbabilityMeasure_map hF, fun n => ?_, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable (measurable_snd_val n).aemeasurable hF,
      AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable (hYm n)]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst_val.aemeasurable hF,
      Measure.map_map hΦm (measurable_pi_lambda _ hvm)]
    rfl
  · set c : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hc_def
    have hcpos : ∀ j, 0 < c j := fun j => by rw [hc_def]; positivity
    set S : Set (CPath d × (ℕ → DPath d)) :=
      ⋂ T : ℕ, ⋂ j : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        ({z | gfun n (T : ℝ≥0) z ≤ c j} ∩
          ⋂ q : ℚ, {z | (q : ℝ).toNNReal ≤ (T : ℝ≥0) → gfun n (q : ℝ).toNNReal z ≤ c j})
      with hS_def
    have hSm : MeasurableSet S := by
      refine MeasurableSet.iInter fun T => MeasurableSet.iInter fun j =>
        MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
          MeasurableSet.iInter fun _ => ?_
      refine (measurableSet_le (measurable_gfun n _) measurable_const).inter
        (MeasurableSet.iInter fun q => ?_)
      by_cases hq : (q : ℝ).toNNReal ≤ (T : ℝ≥0)
      · simp only [hq, true_implies]
        exact measurableSet_le (measurable_gfun n _) measurable_const
      · simp [hq]
    have hFS : ∀ᵐ ω ∂Q, F ω ∈ S := by
      filter_upwards [hconv] with ω hω
      simp only [hS_def, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro T j
      have hev := (tendsto_order.1 (hω (T : ℝ) (Nat.cast_nonneg T))).2 _
        (ENNReal.ofReal_pos.2 (hcpos j))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨N, fun n hn => ⟨?_, fun q hq => ?_⟩⟩
      · exact (pt_bound (hcpos j) (hN n hn) (T : ℝ≥0) (by simp)).le
      · exact (pt_bound (hcpos j) (hN n hn) _ (by exact_mod_cast hq)).le
    have hS : ∀ᵐ z ∂(Q.map F), z ∈ S := (ae_map_iff hF hSm).2 hFS
    filter_upwards [hS] with z hz
    intro T ε hε
    obtain ⟨Tn, hTn⟩ := exists_nat_ge (T : ℝ)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    simp only [hS_def, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq] at hz
    obtain ⟨N, hN⟩ := hz Tn j
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht
    have hTT : t ≤ (Tn : ℝ≥0) := le_trans ht (by exact_mod_cast hTn)
    have hy : ∀ s, ContinuousWithinAt (fun u => (z.2 n).val u - z.1.val u) (Set.Ici s) s :=
      fun s => ((z.2 n).2.1 s).sub z.1.2.continuousWithinAt
    have hle : ‖(z.2 n).val t - z.1.val t‖ ≤ c j := by
      by_contra hcon
      push Not at hcon
      have hex : ∃ s, s ≤ (Tn : ℝ≥0) ∧ c j < ‖(z.2 n).val s - z.1.val s‖ := ⟨t, hTT, hcon⟩
      rw [exists_lt_iff_rat hy continuous_norm] at hex
      rcases hex with h | ⟨q, hq, h⟩
      · exact absurd (hN n hn).1 (not_le.2 h)
      · exact absurd ((hN n hn).2 q hq) (not_le.2 h)
    exact lt_of_le_of_lt hle (by rw [hc_def]; exact hj)


section prod
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

noncomputable def Xr (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (ω : ∀ n, Ω n) (t : ℝ) : Fin d → ℝ :=
  ee d (X n t.toNNReal (ω n))

lemma Xr_cadlag (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (n : ℕ) (ω : ∀ n, Ω n) (i : Fin d) :
    IsCadlag (fun t => Xr X n ω t i) := by
  have hci : Continuous (fun y : EuclideanSpace ℝ (Fin d) => ee d y i) :=
    (continuous_apply i).comp (ee d).continuous
  constructor
  · intro t ht
    have h1 : ContinuousWithinAt (fun s : ℝ => X n s.toNNReal (ω n)) (Set.Ici t) t :=
      ContinuousWithinAt.comp (f := fun s : ℝ => s.toNNReal) (g := fun u => X n u (ω n))
        ((hXpath n (ω n)).1 t.toNNReal) continuous_real_toNNReal.continuousWithinAt
        (fun s (hs : t ≤ s) => (Real.toNNReal_le_toNNReal hs : t.toNNReal ≤ s.toNNReal))
    exact hci.continuousAt.comp_continuousWithinAt h1
  · intro t ht
    obtain ⟨a, ha⟩ := (hXpath n (ω n)).2 t.toNNReal (Real.toNNReal_pos.2 ht)
    have hc : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[<] t) (𝓝[<] t.toNNReal) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact (Real.toNNReal_lt_toNNReal_iff ht).2 hs.2
    exact ⟨ee d a i, (hci.tendsto a).comp (ha.comp hc)⟩

lemma Xr_meas (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t)) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => Xr X n ω t) :=
  (ee d).continuous.measurable.comp ((hXmeas n _).comp (measurable_pi_apply n))

lemma law_Xr (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t)) (n : ℕ) :
    Measure.map (fun f (t : ℝ≥0) => (ee d).symm (f t))
      (Measure.map (fun ω (t : ℝ≥0) => Xr X n ω t) (Measure.infinitePi P)) =
      Measure.map (fun w t => X n t w) (P n) := by
  have hΦm : Measurable (fun (f : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) => (ee d).symm (f t)) :=
    measurable_pi_lambda _ fun t =>
      (ee d).symm.continuous.measurable.comp (measurable_pi_apply t)
  have hp : Measurable (fun ω (t : ℝ≥0) => Xr X n ω t) :=
    measurable_pi_lambda _ fun t => Xr_meas X hXmeas n t
  have hX : Measurable (fun w (t : ℝ≥0) => X n t w) := measurable_pi_lambda _ (hXmeas n)
  rw [Measure.map_map hΦm hp]
  have : ((fun (f : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) => (ee d).symm (f t)) ∘
      (fun ω (t : ℝ≥0) => Xr X n ω t)) = (fun w t => X n t w) ∘ (fun ω => ω n) := by
    funext ω t
    simp only [Function.comp, Xr, Real.toNNReal_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [this, ← Measure.map_map hX (measurable_pi_apply n),
    (measurePreserving_eval_infinitePi P n).map_eq]

lemma Xr_bound (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ)
    {A : Set (∀ n, Ω n)} {S : Set (Ω n)} (h : A ⊆ (fun ω => ω n) ⁻¹' S) :
    Measure.infinitePi P A ≤ P n S :=
  le_trans (measure_mono h) ((measurePreserving_eval_infinitePi P n).measure_preimage_le S)

end prod

lemma tid_base {ι E : Type*} {Ωa : ι → Type*} {Ωb : ι → Type*} {Ω' : Type*}
    [∀ i, MeasurableSpace (Ωa i)] [∀ i, MeasurableSpace (Ωb i)] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Xs : ∀ i, Ωa i → E} {Xs' : ∀ i, Ωb i → E} {Z : Ω' → E} {l : Filter ι}
    {μ : ∀ i, Measure (Ωa i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : ∀ i, Measure (Ωb i)} [∀ i, IsProbabilityMeasure (ν i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistribution Xs l Z μ μ') (hm : ∀ i, AEMeasurable (Xs' i) (ν i))
    (hlaw : ∀ i, (ν i).map (Xs' i) = (μ i).map (Xs i)) :
    TendstoInDistribution Xs' l Z ν μ' where
  forall_aemeasurable := hm
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    have : (fun i => (⟨(ν i).map (Xs' i), Measure.isProbabilityMeasure_map (hm i)⟩ :
        ProbabilityMeasure E)) = fun i => ⟨(μ i).map (Xs i),
          Measure.isProbabilityMeasure_map (h.forall_aemeasurable i)⟩ :=
      funext fun i => Subtype.ext (hlaw i)
    rw [this]
    exact h.tendsto

end EthierKurtz.Taux

open EthierKurtz EthierKurtz.Taux BellWilliams2001.ThresholdPolicy

theorem solution {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t)) (hXpath : ∀ n, HasCadlagPaths (X n))
    (L : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    (hfdd : ∀ (m : ℕ) (τ : Fin m → ℝ≥0),
      TendstoInDistribution (fun n w i => X n (τ i) w) atTop
        (fun (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) i => x.val (τ i))
        P (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}))
    (hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X n t w) (P n)) ∧
      Measure.map (fun z => z.1) Q = (L : Measure _) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by
  classical
  set Pi := Measure.infinitePi P with hPi
  have hX1 : ∀ n ω i, IsCadlag (fun t => Xr X n ω t i) := Xr_cadlag X hXpath
  have hX2 : ∀ n t, 0 ≤ t → Measurable (fun ω => Xr X n ω t) :=
    fun n t _ => Xr_meas X hXmeas n t
  have hΦm : Measurable (fun (f : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) => (ee d).symm (f t)) :=
    measurable_pi_lambda _ fun t =>
      (ee d).symm.continuous.measurable.comp (measurable_pi_apply t)
  -- the limit process on `CPath d` with law `L`
  set x : CPath d → ℝ → Fin d → ℝ := fun ω t => ee d (ω.val t.toNNReal) with hx_def
  have hx : ∀ ω, ContinuousOn (x ω) (Set.Ici 0) := fun ω =>
    ((ee d).continuous.comp (ω.2.comp continuous_real_toNNReal)).continuousOn
  have hxm : ∀ t, 0 ≤ t → Measurable (fun ω => x ω t) := fun t _ =>
    (ee d).continuous.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  have hF : ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ i, 0 ≤ τ i) →
      TendstoInDistribution (fun n ω i => Xr X n ω (τ i)) atTop
        (fun ω i => x ω (τ i)) (fun _ => Pi) (L : Measure (CPath d)) := by
    intro m τ _
    set τ' : Fin m → ℝ≥0 := fun i => (τ i).toNNReal
    set g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → Fin d → ℝ) :=
      fun y i => ee d (y i) with hg
    have hgc : Continuous g := continuous_pi fun i => (ee d).continuous.comp (continuous_apply i)
    have h1 := (hfdd m τ').continuous_comp hgc
    have hlim : (fun ω i => x ω (τ i)) = g ∘ (fun (x : CPath d) i => x.val (τ' i)) := rfl
    rw [hlim]
    refine tid_base h1 (fun n => ?_) (fun n => ?_)
    · exact (measurable_pi_lambda _ fun i => Xr_meas X hXmeas n (τ i)).aemeasurable
    · have hm1 : Measurable (fun w i => X n (τ' i) w) :=
        measurable_pi_lambda _ fun i => hXmeas n _
      have : (fun ω i => Xr X n ω (τ i)) = (g ∘ fun w i => X n (τ' i) w) ∘ (fun ω => ω n) := rfl
      rw [this, ← Measure.map_map (hgc.measurable.comp hm1) (measurable_pi_apply n),
        (measurePreserving_eval_infinitePi P n).map_eq]
  have hM' : ∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      Pi {ω | ∃ s ∈ Set.Icc (0:ℝ) (T:ℝ), ∃ t ∈ Set.Icc (0:ℝ) (T:ℝ),
        |s - t| ≤ δ ∧ ε ≤ ‖Xr X n ω s - Xr X n ω t‖} ≤ ENNReal.ofReal η := by
    intro T ε η hε hη
    obtain ⟨δ, hδ, hR⟩ := hmod (T : ℝ≥0) ε η hε hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hR] with n hn
    refine le_trans (Xr_bound P n ?_) hn
    rintro ω ⟨s, ⟨hs0, hsT⟩, t, ⟨ht0, htT⟩, hst, hlt⟩
    refine ⟨s.toNNReal, t.toNNReal, ?_, ?_, ?_, ?_⟩
    · exact Real.toNNReal_le_iff_le_coe.2 (by simpa using hsT)
    · exact Real.toNNReal_le_iff_le_coe.2 (by simpa using htT)
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht0]; exact hst
    · refine le_trans hlt ?_
      simp only [Xr]
      rw [← map_sub]
      exact norm_ee_le _
  have hcc := ManyServerQED.Scheduling.functional_coupling_from_fdd_and_interval_modulus
    (P := Pi) (P' := (L : Measure (CPath d))) (Xr X) x hX1 hX2 hx hxm hF hM'
  obtain ⟨Λ, _, Q, Y, v, hQ, hId, hIdv, hY, hv, hvm, hconv⟩ :=
    ManyServerQED.Scheduling.continuous_limit_can_be_realized_on_a_path_coupling
      Pi (L : Measure (CPath d)) (Xr X) x hx hcc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hId
  -- enlarge the space with independent copies for the first `N` indices
  set Q2 : Measure (Λ × (∀ n, Ω n)) := Q.prod Pi with hQ2
  have hfst : Q2.map Prod.fst = Q := by rw [hQ2, Measure.map_fst_prod]; simp
  have hsnd : Q2.map Prod.snd = Pi := by rw [hQ2, Measure.map_snd_prod]; simp
  set Y2 : ℕ → Λ × (∀ n, Ω n) → ℝ → Fin d → ℝ :=
    fun n p => if N ≤ n then Y n p.1 else Xr X n p.2 with hY2
  set v2 : Λ × (∀ n, Ω n) → ℝ → Fin d → ℝ := fun p => v p.1 with hv2
  have hYc : ∀ n p i, IsCadlag (fun t => Y2 n p t i) := by
    intro n p i
    by_cases h : N ≤ n
    · simp only [hY2, h, if_true]; exact hY n p.1 i
    · simp only [hY2, h, if_false]; exact hX1 n p.2 i
  have hlaw2 : ∀ n, Measure.map (fun p (t : ℝ≥0) => Y2 n p t) Q2 =
      Measure.map (fun ω (t : ℝ≥0) => Xr X n ω t) Pi := by
    intro n
    by_cases h : N ≤ n
    · have e1 : (fun p (t : ℝ≥0) => Y2 n p t) = (fun l (t : ℝ≥0) => Y n l t) ∘ Prod.fst := by
        funext p t; simp only [hY2, h, if_true, Function.comp]
      rw [e1, ← AEMeasurable.map_map_of_aemeasurable (by rw [hfst]; exact (hN n h).aemeasurable_fst)
        measurable_fst.aemeasurable, hfst, (hN n h).map_eq]
    · have e1 : (fun p (t : ℝ≥0) => Y2 n p t) = (fun ω (t : ℝ≥0) => Xr X n ω t) ∘ Prod.snd := by
        funext p t; simp only [hY2, h, if_false, Function.comp]
      rw [e1, ← Measure.map_map (g := fun ω (t : ℝ≥0) => Xr X n ω t) (f := Prod.snd)
        (measurable_pi_lambda _ fun t => Xr_meas X hXmeas n t) measurable_snd, hsnd]
  have hYm : ∀ n, AEMeasurable (fun p (t : ℝ≥0) => Y2 n p t) Q2 := by
    intro n
    by_cases h : N ≤ n
    · have e1 : (fun p (t : ℝ≥0) => Y2 n p t) = (fun l (t : ℝ≥0) => Y n l t) ∘ Prod.fst := by
        funext p t; simp only [hY2, h, if_true, Function.comp]
      rw [e1]
      exact AEMeasurable.comp_measurable (by rw [hfst]; exact (hN n h).aemeasurable_fst)
        measurable_fst
    · have e1 : (fun p (t : ℝ≥0) => Y2 n p t) = (fun ω (t : ℝ≥0) => Xr X n ω t) ∘ Prod.snd := by
        funext p t; simp only [hY2, h, if_false, Function.comp]
      rw [e1]
      exact ((measurable_pi_lambda (fun ω (t : ℝ≥0) => Xr X n ω t)
        fun t => Xr_meas X hXmeas n t).comp measurable_snd).aemeasurable
  have hconv2 : ∀ᵐ p ∂Q2, ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun n => supDist (Y2 n p) (v2 p) T) atTop (𝓝 0) := by
    have := (Measure.quasiMeasurePreserving_fst (μ := Q) (ν := Pi)).ae hconv
    filter_upwards [this] with p hp T hT
    refine (hp T hT).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [hY2, hv2, hn, if_true]
  obtain ⟨Q', hQ'1, hQ'2, hQ'3, hQ'4⟩ := transfer Q2 Y2 v2 hYc hYm (fun p => hv p.1)
    (fun t => (hvm t).comp measurable_fst) hconv2
  refine ⟨Q', hQ'1, fun n => ?_, ?_, hQ'4⟩
  · rw [hQ'2 n, hlaw2 n]
    exact law_Xr P X hXmeas n
  · apply map_val_inj
    rw [Measure.map_map measurable_subtype_coe measurable_fst]
    have e0 : (Subtype.val ∘ fun z : CPath d × (ℕ → DPath d) => z.1) = fun z => z.1.val := rfl
    rw [e0, hQ'3]
    have e1 : (fun p (t : ℝ≥0) => v2 p t) = (fun l (t : ℝ≥0) => v l t) ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (measurable_pi_lambda _ hvm) measurable_fst, hfst, hIdv.map_eq,
      Measure.map_map hΦm (measurable_pi_lambda _ fun t => hxm t t.2)]
    congr 1
    funext ω t
    simp only [Function.comp, hx_def, Real.toNNReal_coe, ContinuousLinearEquiv.symm_apply_apply]
