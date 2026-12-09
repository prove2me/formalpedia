-- Prove2me | solution 1 for Kyprianou.Ch02.prmFiniteRegionRawMarkedIntegralL1GivenFirstMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T09:20:32.866671+00:00
-- url     : https://prove2.me/submissions/8ad666f1-bef8-4397-bd5d-0bd62437c183

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_e9.hex_dd.Thm_Kyprianou_Ch04_klsSimpleMarkMeanV1
import Theorems.hex_0d.hex_5b.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableAmbientV1
import Theorems.hex_04.hex_cd.Thm_Kyprianou_Ch02_prmFiniteSimpleMarkIntegralMeasurableKLSV1
import Theorems.hex_c4.hex_4f.Thm_Kyprianou_Ch05_prmCountFirstMomentENNRealV1GenericV1
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Nonnegative simple approximants of `|·|`, with values in `range |·| ∪ {0}`. -/
noncomputable def approxAbs (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn (fun x : ℝ => |x|) measurable_abs
    (Set.range (fun x : ℝ => |x|) ∪ {0}) 0 (by simp) n

lemma approxAbs_nonneg (n : ℕ) (x : ℝ) : 0 ≤ approxAbs n x := by
  have hmem : approxAbs n x ∈ Set.range (fun x : ℝ => |x|) ∪ {0} :=
    SimpleFunc.approxOn_mem _ _ n x
  rcases hmem with ⟨y, hy⟩ | hx
  · rw [← hy]
    exact abs_nonneg y
  · rw [hx]

lemma approxAbs_tendsto (x : ℝ) :
    Tendsto (fun n => approxAbs n x) atTop (𝓝 |x|) := by
  apply SimpleFunc.tendsto_approxOn measurable_abs (by simp)
  exact subset_closure (Set.mem_union_left _ ⟨x, rfl⟩)

lemma approxAbs_bound (n : ℕ) (x : ℝ) : |approxAbs n x| ≤ 2 * |x| := by
  have h := SimpleFunc.edist_approxOn_y0_le measurable_abs
    (show (0:ℝ) ∈ Set.range (fun x : ℝ => |x|) ∪ {0} by simp) x n
  rw [edist_dist, edist_dist] at h
  have h2 : ENNReal.ofReal (dist (0:ℝ) |x|) + ENNReal.ofReal (dist (0:ℝ) |x|)
      = ENNReal.ofReal (2 * |x|) := by
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    congr 1
    rw [dist_zero_left, Real.norm_eq_abs, abs_abs]
    ring
  rw [h2] at h
  have h3 := (ENNReal.ofReal_le_ofReal_iff
    (show (0:ℝ) ≤ 2 * |x| from mul_nonneg (by norm_num) (abs_nonneg x))).mp h
  rw [dist_zero_left, Real.norm_eq_abs] at h3
  exact h3

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B)) :
    ∀ t : ℝ≥0, Integrable (fun ω => ∫ z in (Set.Ioc (0:ℝ) (t:ℝ) ×ˢ B), z.2 ∂(N.N ω)) P := by
  intro t
  set R : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) (t:ℝ) ×ˢ B with hRdef
  have hRm : MeasurableSet R := measurableSet_Ioc.prod hB
  have hRfin : LevyStochCalc.Poisson.referenceIntensity ν R ≠ ⊤ := by
    have hprod : LevyStochCalc.Poisson.referenceIntensity ν R
        = (volume.restrict (Set.Ici (0:ℝ))) (Set.Ioc (0:ℝ) (t:ℝ)) * ν B := by
      show ((volume.restrict (Set.Ici (0:ℝ))).prod ν) R
        = (volume.restrict (Set.Ici (0:ℝ))) (Set.Ioc (0:ℝ) (t:ℝ)) * ν B
      rw [hRdef, Measure.prod_prod]
    have hsub : Set.Ioc (0:ℝ) (t:ℝ) ⊆ Set.Ici (0:ℝ) := fun x hx => le_of_lt hx.1
    have hvol : (volume.restrict (Set.Ici (0:ℝ))) (Set.Ioc (0:ℝ) (t:ℝ))
        = ENNReal.ofReal (t:ℝ) := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero]
    rw [hprod, hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  have hNfin : ∀ᵐ ω ∂P, N.N ω R ≠ ⊤ := by
    filter_upwards [N.integer_valued hRm hRfin] with ω hω
    obtain ⟨n, hn⟩ := hω
    rw [hn]
    exact ENNReal.natCast_ne_top n
  have hcount : (∫⁻ ω, N.N ω R ∂P) < ⊤ := by
    rw [Kyprianou.Ch05.prmCountFirstMomentENNRealV1GenericV1 P ν N R hRm]
    exact lt_top_iff_ne_top.mpr hRfin
  have hFn_meas : ∀ n, Measurable (fun ω => ∫ z in R, approxAbs n z.2 ∂(N.N ω)) :=
    fun n => Kyprianou.Ch02.prmFiniteSimpleMarkIntegralMeasurableKLSV1 P ν N R hRm (approxAbs n)
  have hFn_eq : ∀ n ω, (∫ z in R, approxAbs n z.2 ∂(N.N ω))
      = (∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω)).toReal := by
    intro n ω
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun z => approxAbs_nonneg n z.2))
      (((approxAbs n).measurable.comp measurable_snd).aestronglyMeasurable)
  have hMn : ∀ n, (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) ≠ ⊤ :=
    fun n => ENNReal.sum_ne_top.mpr (fun r _ => ENNReal.ofReal_ne_top)
  have hHn_le : ∀ n ω, (∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω))
      ≤ (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) * N.N ω R := by
    intro n ω
    calc (∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω))
        ≤ ∫⁻ _z in R, (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) ∂(N.N ω) :=
          lintegral_mono fun z => Finset.single_le_sum (fun i _ => zero_le)
            (SimpleFunc.mem_range_self _ z.2)
      _ = (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) * N.N ω R :=
          setLIntegral_const _ _
  have hHn_ne_top : ∀ n, ∀ᵐ ω ∂P,
      (∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω)) ≠ ⊤ := by
    intro n
    filter_upwards [hNfin] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hMn n) hω) (hHn_le n ω)
  have hHn_ae : ∀ n, (fun ω => ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω))
      =ᵐ[P] (fun ω => ENNReal.ofReal (∫ z in R, approxAbs n z.2 ∂(N.N ω))) := by
    intro n
    filter_upwards [hHn_ne_top n] with ω hω
    rw [hFn_eq n ω, ENNReal.ofReal_toReal hω]
  have hper_n : ∀ n, (∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω) ∂P)
      = ENNReal.ofReal ((t:ℝ) * ∫ x in B, approxAbs n x ∂ν) := by
    intro n
    have htoReal : (∫⁻ ω, ENNReal.ofReal (∫ z in R, approxAbs n z.2 ∂(N.N ω)) ∂P).toReal
        = (t:ℝ) * ∫ x in B, approxAbs n x ∂ν := by
      rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (fun ω => setIntegral_nonneg hRm (fun z _ => approxAbs_nonneg n z.2)))
        (hFn_meas n).aestronglyMeasurable]
      exact Kyprianou.Ch04.klsSimpleMarkMeanV1 P ν N B hB hfinite (approxAbs n) t
    have hne : (∫⁻ ω, ENNReal.ofReal (∫ z in R, approxAbs n z.2 ∂(N.N ω)) ∂P) ≠ ⊤ := by
      have h1 : (∫⁻ ω, ENNReal.ofReal (∫ z in R, approxAbs n z.2 ∂(N.N ω)) ∂P)
          ≤ (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) * (∫⁻ ω, N.N ω R ∂P) := by
        rw [← lintegral_congr_ae (hHn_ae n)]
        calc (∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω) ∂P)
            ≤ ∫⁻ ω, (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) * N.N ω R ∂P :=
              lintegral_mono_ae (ae_of_all _ (fun ω => hHn_le n ω))
          _ = (∑ r ∈ (approxAbs n).range, ENNReal.ofReal r) * (∫⁻ ω, N.N ω R ∂P) :=
              lintegral_const_mul _ (N.measurable_eval hRm)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hMn n) hcount.ne) h1
    rw [lintegral_congr_ae (hHn_ae n), ← ENNReal.ofReal_toReal hne, htoReal]
  have hDCT : Tendsto (fun n => ∫ x in B, approxAbs n x ∂ν) atTop
      (𝓝 (∫ x in B, |x| ∂ν)) := by
    have hbound_int : Integrable (fun x : ℝ => 2 * |x|) (ν.restrict B) :=
      hfirst.abs.const_mul 2
    have hlim : Tendsto (fun n => ∫ x, approxAbs n x ∂(ν.restrict B)) atTop
        (𝓝 (∫ x, |x| ∂(ν.restrict B))) := by
      apply tendsto_integral_of_dominated_convergence (fun x : ℝ => 2 * |x|)
      · intro n
        exact ((approxAbs n).measurable).aestronglyMeasurable
      · exact hbound_int
      · intro n
        exact ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs]
          exact approxAbs_bound n x)
      · exact ae_of_all _ (fun x => approxAbs_tendsto x)
    exact hlim
  have hliminf : Filter.liminf
      (fun n => ∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω) ∂P) atTop
      = ENNReal.ofReal ((t:ℝ) * ∫ x in B, |x| ∂ν) := by
    have hconv : Tendsto (fun n => ENNReal.ofReal ((t:ℝ) * ∫ x in B, approxAbs n x ∂ν))
        atTop (𝓝 (ENNReal.ofReal ((t:ℝ) * ∫ x in B, |x| ∂ν))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hDCT.const_mul (t:ℝ))
    have hfun : (fun n => ∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω) ∂P)
        = (fun n => ENNReal.ofReal ((t:ℝ) * ∫ x in B, approxAbs n x ∂ν)) :=
      funext fun n => hper_n n
    rw [hfun]
    exact hconv.liminf_eq
  have hFatou_pt : ∀ ω, (∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω))
      ≤ Filter.liminf (fun n => ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2)
        ∂(N.N ω)) atTop := by
    intro ω
    have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (approxAbs n z.2))
        ((N.N ω).restrict R) :=
      fun n => (ENNReal.measurable_ofReal.comp
        ((approxAbs n).measurable.comp measurable_snd)).aemeasurable
    have hfat := lintegral_liminf_le' (μ := (N.N ω).restrict R) (u := atTop) hmeas
    have hlim : (∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω))
        = ∫⁻ z, Filter.liminf (fun n => ENNReal.ofReal (approxAbs n z.2)) atTop
          ∂((N.N ω).restrict R) := by
      apply lintegral_congr
      intro z
      exact (((ENNReal.continuous_ofReal.tendsto _).comp
        (approxAbs_tendsto z.2)).liminf_eq).symm
    rw [hlim]
    exact hfat
  have hHbound : (∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω) ∂P)
      ≤ ENNReal.ofReal ((t:ℝ) * ∫ x in B, |x| ∂ν) := by
    have hmeasHn : ∀ n, AEMeasurable
        (fun ω => ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2) ∂(N.N ω)) P :=
      fun n => ((ENNReal.measurable_ofReal.comp (hFn_meas n)).aemeasurable).congr
        (hHn_ae n).symm
    calc (∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω) ∂P)
        ≤ ∫⁻ ω, Filter.liminf (fun n => ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2)
            ∂(N.N ω)) atTop ∂P :=
          lintegral_mono fun ω => hFatou_pt ω
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal (approxAbs n z.2)
            ∂(N.N ω) ∂P) atTop :=
          lintegral_liminf_le' (u := atTop) hmeasHn
      _ = ENNReal.ofReal ((t:ℝ) * ∫ x in B, |x| ∂ν) := hliminf
  have hF_meas : Measurable (fun ω => ∫ z in R, z.2 ∂(N.N ω)) :=
    Kyprianou.Ch02.prmMarkedIntegralMeasurableAmbientV1 P ν N R hRm
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc (∫⁻ ω, ENNReal.ofReal ‖(∫ z in R, z.2 ∂(N.N ω))‖ ∂P)
      ≤ ∫⁻ ω, ∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω) ∂P :=
        lintegral_mono fun ω => by
          have hnb : ‖(∫ z in R, z.2 ∂(N.N ω))‖
              ≤ (∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω)).toReal := by
            have h := norm_integral_le_lintegral_norm (μ := (N.N ω).restrict R)
              (fun z : ℝ × ℝ => z.2)
            have h2 : (∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂((N.N ω).restrict R))
                = ∫⁻ z in R, ENNReal.ofReal |z.2| ∂(N.N ω) := by
              apply lintegral_congr
              intro z
              rw [Real.norm_eq_abs]
            rw [h2] at h
            exact h
          exact le_trans (ENNReal.ofReal_le_ofReal hnb) ENNReal.ofReal_toReal_le
    _ < ⊤ := lt_of_le_of_lt hHbound (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
