-- Prove2me | solution 1 for FiniteEnergyPlane.exists_continuousOn_rep_cylW2p
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:41:48.133975+00:00
-- url     : https://prove2.me/submissions/3e84d892-9715-4095-ad11-d8bbd3995b4f

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_d9.hex_c6.Thm_FiniteEnergyPlane_enorm_add_enorm_le_eLpNorm_cylJet
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.OpenPos



/-!
# R: bounded continuous representatives in the cylindrical `W^{2,4}` space

Glue over the published pointwise bound `enorm_add_enorm_le_eLpNorm_cylJet`: the jets of test maps
have continuous representatives `(v, w Dv)` on the punctured disk with sup bounded by the jet norm;
these are uniformly Cauchy along an approximating sequence, the uniform limit is the representative,
and uniqueness of continuous a.e. representatives gives linearity.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KRRR

abbrev L1 := ℂ [×1]→L[ℝ] ℂ

abbrev Ds (Γ₀ : Finset ℂ) : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)

variable {Γ₀ : Finset ℂ}

lemma isOpen_Ds : IsOpen (Ds Γ₀) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed

lemma continuous_w (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

lemma measurable_dens (Γ₀ : Finset ℂ) :
    Measurable fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
  (((continuous_w Γ₀).measurable.inv).pow_const 2).ennreal_ofReal

lemma eLp4 {F : Type*} [NormedAddCommGroup F] (f : ℂ → F) (μ : Measure ℂ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ y, ‖f y‖ₑ ^ 4 ∂μ := by
  have h4 : (4 : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) := by norm_num
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 4) (by norm_num)
  have e1 : ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e1, ENNReal.rpow_natCast] at this
  rw [h4, this]
  congr 1
  funext y
  rw [ENNReal.rpow_natCast]

lemma vol_Γ₀ : volume.restrict (ball (0 : ℂ) 1) (Γ₀ : Set ℂ) = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (Γ₀.finite_toSet.measure_zero volume).le)
    bot_le

lemma ae_mem_Ds : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ Ds Γ₀ := by
  have hac : cylDiskMeasure Γ₀ ≪ volume.restrict (ball (0 : ℂ) 1) :=
    withDensity_absolutelyContinuous _ _
  have h1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ ball (0 : ℂ) 1 :=
    hac.ae_le (ae_restrict_mem measurableSet_ball)
  have h2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∉ (Γ₀ : Set ℂ) := by
    rw [ae_iff]
    simpa using hac (vol_Γ₀ (Γ₀ := Γ₀))
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

/-- Continuous maps on the punctured disk that agree a.e. agree everywhere there. -/
lemma eqOn_of_ae {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : ContinuousOn f (Ds Γ₀)) (hg : ContinuousOn g (Ds Γ₀))
    (h : f =ᵐ[cylDiskMeasure Γ₀] g) : EqOn f g (Ds Γ₀) := by
  have h1 : volume.restrict (ball (0 : ℂ) 1) ≪ cylDiskMeasure Γ₀ := by
    refine withDensity_absolutelyContinuous' (measurable_dens Γ₀).aemeasurable ?_
    have h0 : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), z ∉ (Γ₀ : Set ℂ) := by
      rw [ae_iff]; simpa using vol_Γ₀ (Γ₀ := Γ₀)
    filter_upwards [h0] with z hz
    have hw : 0 < cylWeight Γ₀ z :=
      Finset.prod_pos fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ hp))
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h2 : volume.restrict (Ds Γ₀) ≪ cylDiskMeasure Γ₀ := fun s hs =>
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono diff_subset le_rfl) (h1 hs)
  exact Measure.eqOn_open_of_ae_eq (h2.ae_le h) isOpen_Ds hf hg

/-! ### Test maps and their jets -/

lemma iter_vanish {v : ℂ → ℂ} {r : ℝ} (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → v z = 0)
    (k : ℕ) (z : ℂ) (hz : ∃ p ∈ Γ₀, ‖z - p‖ < r) : iteratedFDeriv ℝ k v z = 0 := by
  obtain ⟨p, hp, hzp⟩ := hz
  have hev : v =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    have : ∀ᶠ y in 𝓝 z, ‖y - p‖ < r :=
      ((continuous_id.sub continuous_const).norm.tendsto z).eventually (eventually_lt_nhds hzp)
    exact this.mono fun y hy => h0 y ⟨p, hp, hy⟩
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

lemma memLp_vanish {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → f z = 0) :
    MemLp f 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ y, ‖f y‖ₑ ^ 4 ∂cylDiskMeasure Γ₀ < ⊤ := by
    unfold cylDiskMeasure
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_dens Γ₀)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc ∫⁻ y in ball (0 : ℂ) 1, ((fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) *
          fun y => ‖f y‖ₑ ^ 4) y
        ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          by_cases hnear : ∃ p ∈ Γ₀, ‖y - p‖ < r
          · simp [h0 y hnear]
          · push_neg at hnear
            have hw : r ^ Γ₀.card ≤ cylWeight Γ₀ y := by
              rw [← Finset.prod_const]
              exact Finset.prod_le_prod (fun _ _ => hr.le) hnear
            have hd : ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) ≤
                ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) :=
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (inv_nonneg.2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (inv_anti₀ (by positivity) hw) 2)
            have hf' : ‖f y‖ₑ ^ 4 ≤ ENNReal.ofReal M ^ 4 :=
              pow_le_pow_left₀ bot_le (by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hM y (ball_subset_closedBall hy))) 4
            exact mul_le_mul' hd hf'
      _ = ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 *
          volume (ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) measure_ball_lt_top
  rw [← eLp4] at hlt
  refine lt_top_iff_ne_top.2 fun h => ?_
  rw [h] at hlt
  simp at hlt

/-- The smooth maps vanishing near `Γ₀`. -/
abbrev Sm (Γ₀ : Finset ℂ) : Set (ℂ → ℂ) := cylTestMaps Γ₀

lemma Sm_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v + u ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  obtain ⟨hu, r2, hr2, h2⟩ := hu
  refine ⟨hv.add hu, min r1 r2, lt_min hr1 hr2, fun z ⟨p, hp, hz⟩ => ?_⟩
  rw [Pi.add_apply, h1 z ⟨p, hp, hz.trans_le (min_le_left _ _)⟩,
    h2 z ⟨p, hp, hz.trans_le (min_le_right _ _)⟩, add_zero]

lemma Sm_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : c • v ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  exact ⟨hv.const_smul c, r1, hr1, fun z hz => by rw [Pi.smul_apply, h1 z hz, smul_zero]⟩

lemma Sm_zero : (0 : ℂ → ℂ) ∈ Sm Γ₀ := ⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩

lemma Sm_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v - u ∈ Sm Γ₀ := by
  have := Sm_add hv (Sm_smul (-1) hu)
  simpa [sub_eq_add_neg] using this

lemma cAt {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) (z : ℂ) : ContDiffAt ℝ k v z :=
  (hv.1.of_le (by exact_mod_cast le_top)).contDiffAt

lemma cont_iter {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) :
    Continuous fun z => iteratedFDeriv ℝ k v z :=
  hv.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma memLp0 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : MemLp v 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish hv.1.continuous hr h0

lemma memLp1 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish ((continuous_w Γ₀).smul (cont_iter hv 1)) hr fun z hz => by
    rw [iter_vanish h0 1 z hz, smul_zero]

lemma memLp2 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish (((continuous_w Γ₀).pow 2).smul (cont_iter hv 2)) hr fun z hz => by
    rw [iter_vanish h0 2 z hz, smul_zero]

lemma lpz_eq {X : Type} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ f = hf.toLp f := dif_pos hf

lemma lpz_add {X : Type} [NormedAddCommGroup X] {f g h : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀))
    (hh : ∀ z, h z = f z + g z) :
    cylLpOrZero Γ₀ h = cylLpOrZero Γ₀ f + cylLpOrZero Γ₀ g := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] f + g := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.add hg).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hg, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
    Lp.coeFn_add (hf.toLp f) (hg.toLp g), hae] with z a b c d e
  rw [a, d, Pi.add_apply, b, c, e, Pi.add_apply]

lemma lpz_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f h : ℂ → X} (r : ℝ)
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hh : ∀ z, h z = r • f z) :
    cylLpOrZero Γ₀ h = r • cylLpOrZero Γ₀ f := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] r • f := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.const_smul r).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hae] with z a b c d
  rw [a, c, Pi.smul_apply, b, d, Pi.smul_apply]

lemma jet2_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v + u) = cylJet2 Γ₀ v + cylJet2 Γ₀ u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_add (memLp0 hv) (memLp0 hu) fun z => rfl
  · exact lpz_add (memLp1 hv) (memLp1 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 1 z) (cAt hu 1 z), smul_add]
  · exact lpz_add (memLp2 hv) (memLp2 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 2 z) (cAt hu 2 z), smul_add]

lemma jet2_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    cylJet2 Γ₀ (c • v) = c • cylJet2 Γ₀ v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_smul c (memLp0 hv) fun z => rfl
  · exact lpz_smul c (memLp1 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 1 z), smul_comm]
  · exact lpz_smul c (memLp2 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 2 z), smul_comm]

lemma jet2_zero : cylJet2 Γ₀ (0 : ℂ → ℂ) = 0 := by
  have h := jet2_smul (Γ₀ := Γ₀) 0 Sm_zero
  simpa using h

lemma jet2_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v - u) = cylJet2 Γ₀ v - cylJet2 Γ₀ u := by
  have h := jet2_add hv (Sm_smul (-1) hu)
  rw [jet2_smul _ hu] at h
  simpa [sub_eq_add_neg] using h

/-- Every element of the span of jets of test sections is the jet of a test map. -/
lemma mem_span_jet2 {y : CylJet2 Γ₀}
    (hy : y ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)) :
    ∃ v ∈ Sm Γ₀, y = cylJet2 Γ₀ v := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  | zero => exact ⟨0, Sm_zero, jet2_zero.symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨u, hu, rfl⟩ := ih'
    exact ⟨v + u, Sm_add hv hu, (jet2_add hv hu).symm⟩
  | smul r y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨r • v, Sm_smul r hv, (jet2_smul r hv).symm⟩

/-! ### The pointwise bound for test maps -/

/-- Value and weighted derivative of a map. -/
def fv (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ × L1 :=
  (v z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)

lemma continuous_fv {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : Continuous (fv Γ₀ v) :=
  hv.1.continuous.prodMk ((continuous_w Γ₀).smul (cont_iter hv 1))

lemma fv_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) (z : ℂ) :
    fv Γ₀ (v - u) z = fv Γ₀ v z - fv Γ₀ u z := by
  simp only [fv, Pi.sub_apply, Prod.mk_sub_mk]
  rw [iteratedFDeriv_sub_apply (cAt hv 1 z) (cAt hu 1 z), smul_sub]

lemma eLpNorm_eq_norm {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    eLpNorm f 4 (cylDiskMeasure Γ₀) = ENNReal.ofReal ‖cylLpOrZero Γ₀ f‖ := by
  rw [lpz_eq hf, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

lemma morrey (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Sm Γ₀, ∀ z ∈ Ds Γ₀, ‖fv Γ₀ v z‖ ≤ K * ‖cylJet2 Γ₀ v‖ := by
  obtain ⟨C, hC0, hM⟩ := enorm_add_enorm_le_eLpNorm_cylJet Γ₀ hΓ₀
  refine ⟨3 * C, by positivity, fun v hv z hz => ?_⟩
  have h2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) v (Ds Γ₀) := fun z _ =>
    (cAt hv 2 z).contDiffWithinAt
  have h := hM v (by exact_mod_cast h2) z hz
  rw [eLpNorm_eq_norm (memLp0 hv), eLpNorm_eq_norm (memLp1 hv), eLpNorm_eq_norm (memLp2 hv),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _), ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have n1 : ‖cylLpOrZero Γ₀ v‖ ≤ ‖cylJet2 Γ₀ v‖ := norm_fst_le (cylJet2 Γ₀ v)
  have n2 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_fst_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  have n3 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_snd_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  calc ‖fv Γ₀ v z‖ ≤ ‖v z‖ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ :=
        norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩
    _ ≤ C * (‖cylLpOrZero Γ₀ v‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖) := h
    _ ≤ C * (‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖) := by gcongr
    _ = 3 * C * ‖cylJet2 Γ₀ v‖ := by ring

def morK (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : ℝ := Classical.choose (morrey hΓ₀)

lemma morK_nonneg (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : 0 ≤ morK hΓ₀ :=
  (Classical.choose_spec (morrey hΓ₀)).1

lemma morK_spec (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) {z : ℂ}
    (hz : z ∈ Ds Γ₀) : ‖fv Γ₀ v z‖ ≤ morK hΓ₀ * ‖cylJet2 Γ₀ v‖ :=
  (Classical.choose_spec (morrey hΓ₀)).2 v hv z hz

lemma jet2_fst_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).1 : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v := by
  show ((cylLpOrZero Γ₀ v : CylLp Γ₀ ℂ) : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v
  rw [lpz_eq (memLp0 hv)]
  exact (memLp0 hv).coeFn_toLp

lemma jet2_snd_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).2.1 : ℂ → L1) =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by
  show ((cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) : CylLp Γ₀ L1) :
    ℂ → L1) =ᵐ[cylDiskMeasure Γ₀] _
  rw [lpz_eq (memLp1 hv)]
  exact (memLp1 hv).coeFn_toLp

/-! ### The representative -/

lemma rep_exists (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x : CylJet2 Γ₀) (hx : x ∈ cylW2p Γ₀) :
    ∃ f : ℂ → ℂ × L1, ContinuousOn f (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, f z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖f z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, f z = ((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z) := by
  have hx' : x ∈ closure (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) :
      Set (CylJet2 Γ₀)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv hyv using fun n => mem_span_jet2 (hy n)
  have hK := morK_nonneg hΓ₀
  have hUC : UniformCauchySeqOn (fun n => fv Γ₀ (v n)) atTop (Ds Γ₀) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyx.cauchySeq (ε / (morK hΓ₀ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have h1 := morK_spec hΓ₀ (Sm_sub (hv m) (hv n)) hz
    rw [jet2_sub (hv m) (hv n), ← hyv m, ← hyv n, ← dist_eq_norm, fv_sub (hv m) (hv n),
      ← dist_eq_norm] at h1
    calc dist (fv Γ₀ (v m) z) (fv Γ₀ (v n) z) ≤ morK hΓ₀ * dist (y m) (y n) := h1
      _ ≤ morK hΓ₀ * (ε / (morK hΓ₀ + 1)) := by gcongr; exact (hN m hm n hn).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have hlim : ∀ z ∈ Ds Γ₀, ∃ L, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 L) :=
    fun z hz => cauchySeq_tendsto_of_complete (hUC.cauchySeq hz)
  choose! L hL using hlim
  classical
  let F : ℂ → ℂ × L1 := fun z => if z ∈ Ds Γ₀ then L z else 0
  have hFL : ∀ z ∈ Ds Γ₀, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 (F z)) := fun z hz => by
    simp only [F, if_pos hz]; exact hL z hz
  have hTU := hUC.tendstoUniformlyOn_of_tendsto hFL
  refine ⟨F, hTU.continuousOn (Frequently.of_forall fun n => (continuous_fv (hv n)).continuousOn),
    fun z hz => if_neg hz, fun z hz => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hFL z hz).norm ((hyx.norm).const_mul (morK hΓ₀))
      fun n => ?_
    have := morK_spec hΓ₀ (hv n) hz
    rw [← hyv n] at this
    exact this
  · have t1 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).1 : ℂ → ℂ)) atTop
        (x.1 : ℂ → ℂ) := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hyx)
    have t2 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) :=
      tendstoInMeasure_of_tendsto_Lp (((continuous_fst.comp continuous_snd).tendsto x).comp hyx)
    obtain ⟨ns, hns, h1⟩ := t1.exists_seq_tendsto_ae
    have t2' : TendstoInMeasure (cylDiskMeasure Γ₀) (fun i => ((y (ns i)).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) := fun ε hε => (t2 ε hε).comp hns.tendsto_atTop
    obtain ⟨ms, hms, h2⟩ := t2'.exists_seq_tendsto_ae
    have hj1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n, ((y n).1 : ℂ → ℂ) z = v n z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_fst_ae (hv n)
    have hj2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n,
        ((y n).2.1 : ℂ → L1) z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (v n) z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_snd_ae (hv n)
    filter_upwards [h1, h2, hj1, hj2, ae_mem_Ds] with z a b c d e
    have hsub : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop (𝓝 (F z)) :=
      (hFL z e).comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
    have hsub2 : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop
        (𝓝 (((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z))) := by
      have a' := a.comp hms.tendsto_atTop
      refine (a'.prodMk_nhds b).congr fun i => ?_
      simp only [Function.comp_apply, fv, c, d]
    exact tendsto_nhds_unique hsub hsub2

variable (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)

def rep (x : cylW2p Γ₀) : ℂ → ℂ × L1 := Classical.choose (rep_exists hΓ₀ x x.2)

lemma rep_spec (x : cylW2p Γ₀) :
    ContinuousOn (rep hΓ₀ x) (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, rep hΓ₀ x z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖rep hΓ₀ x z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, rep hΓ₀ x z =
        (((x : CylJet2 Γ₀).1 : ℂ → ℂ) z, ((x : CylJet2 Γ₀).2.1 : ℂ → L1) z) :=
  Classical.choose_spec (rep_exists hΓ₀ x x.2)

set_option maxHeartbeats 1000000 in
lemma rep_add (x y : cylW2p Γ₀) : rep hΓ₀ (x + y) = rep hΓ₀ x + rep hΓ₀ y := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.add (rep_spec hΓ₀ y).1) ?_ hz
    have ha := Lp.coeFn_add ((x : CylJet2 Γ₀).1) ((y : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_add ((x : CylJet2 Γ₀).2.1) ((y : CylJet2 Γ₀).2.1)
    have e1 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).1 = (x : CylJet2 Γ₀).1 + (y : CylJet2 Γ₀).1 :=
      rfl
    have e2 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).2.1 =
        (x : CylJet2 Γ₀).2.1 + (y : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (x + y)).2.2.2, (rep_spec hΓ₀ x).2.2.2,
      (rep_spec hΓ₀ y).2.2.2, ha, hb] with z a b c d f
    rw [a, Pi.add_apply, b, c, e1, e2, Prod.mk_add_mk]
    exact Prod.ext d f
  · rw [Pi.add_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz,
      (rep_spec hΓ₀ y).2.1 z hz, add_zero]

set_option maxHeartbeats 1000000 in
lemma rep_smul (r : ℝ) (x : cylW2p Γ₀) : rep hΓ₀ (r • x) = r • rep hΓ₀ x := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.const_smul r) ?_ hz
    have ha := Lp.coeFn_smul r ((x : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_smul r ((x : CylJet2 Γ₀).2.1)
    have e1 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).1 = r • (x : CylJet2 Γ₀).1 := rfl
    have e2 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).2.1 = r • (x : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (r • x)).2.2.2, (rep_spec hΓ₀ x).2.2.2, ha, hb]
      with z a b d f
    rw [a, Pi.smul_apply, b, e1, e2, Prod.smul_mk]
    exact Prod.ext d f
  · rw [Pi.smul_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz]
    exact (smul_zero (A := ℂ × L1) r).symm

def Ul : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × L1) where
  toFun := rep hΓ₀
  map_add' := rep_add hΓ₀
  map_smul' r x := by simp [rep_smul hΓ₀]

end KRRR

end

open KRRR in
theorem exists_continuousOn_rep_cylW2p_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) :=
  ⟨Ul hΓ₀, morK hΓ₀, fun x => (rep_spec hΓ₀ x).1, fun x z hz => (rep_spec hΓ₀ x).2.2.1 z hz,
    fun x => (rep_spec hΓ₀ x).2.2.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) :=
  FiniteEnergyPlane.exists_continuousOn_rep_cylW2p_aux Γ₀ hΓ₀
