-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_chartDbarMap
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-09T21:46:02.635506+00:00
-- url     : https://prove2.me/submissions/d7d1ba37-c7c6-43b5-a427-f6e45124e0b8

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Theorems.hex_f7.hex_63.Thm_FiniteEnergyPlane_exists_clm_boundedContinuous_rep_diskW2p
import Theorems.hex_aa.hex_b1.Thm_Nemytskii_iteratedFDeriv_bounds_of_contDiffOn_prod_univ
import Theorems.hex_e1.hex_38.Thm_Nemytskii_exists_contDiff_superposition

open MeasureTheory Metric Set Filter Topology BoundedContinuousFunction
open scoped ENNReal ContDiff

/-!
# D-N basics: smooth maps on the closed disk and their `L⁴` jets
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

noncomputable section

namespace DNU

abbrev L1 := ℂ [×1]→L[ℝ] V 1

instance : IsFiniteMeasure diskMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-! ### The radial retraction onto the closed disk -/

def rt (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

lemma continuous_rt : Continuous rt := by
  have h : Continuous (fun z : ℂ => (max 1 ‖z‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀ fun z => by positivity
  exact h.smul continuous_id

lemma rt_mem (z : ℂ) : rt z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, rt, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < max 1 ‖z‖)]
  rw [inv_mul_le_iff₀ (by positivity)]
  simp

lemma rt_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : rt z = z := by
  rw [mem_closedBall_zero_iff] at hz
  simp [rt, max_eq_left hz]

lemma rt_rt (z : ℂ) : rt (rt z) = rt z := rt_eq (rt_mem z)

/-! ### Smooth maps on the closed disk -/

lemma uniqueDiffOn_cb : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

lemma iter_eq {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedFDerivWithin ℝ j v (closedBall 0 1) z = iteratedFDeriv ℝ j v z :=
  iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_cb
    ((hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (by exact_mod_cast le_top))
    (ball_subset_closedBall hz)

lemma contAt {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ j v z :=
  (hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (by exact_mod_cast le_top)

lemma contOn_iter {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) :
    ContinuousOn (iteratedFDerivWithin ℝ j v (closedBall 0 1)) (closedBall 0 1) :=
  hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_cb

lemma memLp_iter {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) (j : ℕ) :
    MemLp (iteratedFDeriv ℝ j v) 4 diskMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contOn_iter hv j)
  have hco : ContinuousOn (iteratedFDeriv ℝ j v) (ball 0 1) :=
    ((contOn_iter hv j).mono ball_subset_closedBall).congr fun z hz => (iter_eq hv j hz).symm
  refine MemLp.of_bound (hco.aestronglyMeasurable measurableSet_ball) C ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
  rw [← iter_eq hv j hz]
  exact hC z (ball_subset_closedBall hz)

lemma memLp_val {v : ℂ → V 1} (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    MemLp v 4 diskMeasure := by
  have h := memLp_iter hv 0
  refine h.of_le ?_ ?_
  · exact (hv.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  · exact Eventually.of_forall fun z => by simp [norm_iteratedFDeriv_zero]

lemma diskLpOrZero_eq {X : Type*} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 diskMeasure) :
    diskLpOrZero f = hf.toLp f := dif_pos hf

lemma diskLpOrZero_add {X : Type*} [NormedAddCommGroup X] {f g h : ℂ → X}
    (hf : MemLp f 4 diskMeasure) (hg : MemLp g 4 diskMeasure)
    (hh : ∀ z ∈ ball (0 : ℂ) 1, h z = f z + g z) :
    diskLpOrZero h = diskLpOrZero f + diskLpOrZero g := by
  have hae : h =ᵐ[diskMeasure] f + g := ae_restrict_of_forall_mem measurableSet_ball hh
  have hm : MemLp h 4 diskMeasure := (hf.add hg).ae_eq hae.symm
  rw [diskLpOrZero_eq hf, diskLpOrZero_eq hg, diskLpOrZero_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hae] with z a b c d e
  rw [a, d, Pi.add_apply, b, c, e, Pi.add_apply]

lemma diskLpOrZero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f h : ℂ → X} (r : ℝ)
    (hf : MemLp f 4 diskMeasure) (hh : ∀ z ∈ ball (0 : ℂ) 1, h z = r • f z) :
    diskLpOrZero h = r • diskLpOrZero f := by
  have hae : h =ᵐ[diskMeasure] r • f := ae_restrict_of_forall_mem measurableSet_ball hh
  have hm : MemLp h 4 diskMeasure := (hf.const_smul r).ae_eq hae.symm
  rw [diskLpOrZero_eq hf, diskLpOrZero_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hae] with z a b c d
  rw [a, c, Pi.smul_apply, b, d, Pi.smul_apply]

/-- The smooth maps on the closed disk. -/
def Sm : Set (ℂ → V 1) := {v | ContDiffOn ℝ ∞ v (closedBall 0 1)}

lemma jet2_add {v w : ℂ → V 1} (hv : v ∈ Sm) (hw : w ∈ Sm) :
    diskJet2 (v + w) = diskJet2 v + diskJet2 w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact diskLpOrZero_add (memLp_val hv) (memLp_val hw) fun z _ => rfl
  · exact diskLpOrZero_add (memLp_iter hv 1) (memLp_iter hw 1) fun z hz =>
      iteratedFDeriv_add_apply (contAt hv 1 hz) (contAt hw 1 hz)
  · exact diskLpOrZero_add (memLp_iter hv 2) (memLp_iter hw 2) fun z hz =>
      iteratedFDeriv_add_apply (contAt hv 2 hz) (contAt hw 2 hz)

lemma jet2_smul (r : ℝ) {v : ℂ → V 1} (hv : v ∈ Sm) : diskJet2 (r • v) = r • diskJet2 v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact diskLpOrZero_smul r (memLp_val hv) fun z _ => rfl
  · exact diskLpOrZero_smul r (memLp_iter hv 1) fun z hz =>
      iteratedFDeriv_const_smul_apply (contAt hv 1 hz)
  · exact diskLpOrZero_smul r (memLp_iter hv 2) fun z hz =>
      iteratedFDeriv_const_smul_apply (contAt hv 2 hz)

lemma jet2_zero : diskJet2 (0 : ℂ → V 1) = 0 := by
  have h := jet2_smul 0 (show (0 : ℂ → V 1) ∈ Sm from contDiffOn_const)
  simpa using h

/-- Every element of the span of jets of tangent sections is the jet of a smooth map. -/
lemma mem_span_jet2 (e : ℂ → V 1) (c₀ : ℝ → ℂ) {y : DiskJet2}
    (hy : y ∈ Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀)) :
    ∃ v ∈ Sm, y = diskJet2 v := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  | zero => exact ⟨0, contDiffOn_const, jet2_zero.symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨w, hw, rfl⟩ := ih'
    exact ⟨v + w, hv.add hw, (jet2_add hv hw).symm⟩
  | smul r y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨r • v, hv.const_smul r, (jet2_smul r hv).symm⟩

end DNU

end

end FiniteEnergyPlane

/-!
# D-N glue, layer 1: radius, cutoff and the pointwise integrands

`ptW` is `chartDbarPoint` written with derivatives within `closedBall 0 1 ×ˢ ball 0 ρ`; it is smooth
on `closedBall 0 1 ×ˢ (ball 0 ρ ×ˢ univ)` and equals `chartDbarPoint` (with its derivative) at
interior points. `Ψ0`, `Ψ1`, `Ψ2` are the cut-off integrands of the two jet components.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

set_option maxHeartbeats 1000000

noncomputable section

namespace DNG

open DNU

/-! ### Radius and cutoff -/

lemma exists_radius {Φ : ℂ × V 1 → V 1} {r : ℝ} (hr : 0 < r)
    (hΦ : ContinuousOn Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r)) {O : Set (V 1)}
    (hO : IsOpen O) (hne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) ρ, Φ q ∈ O := by
  set C := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : V 1) (r / 2)
  have hCs : C ⊆ closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r :=
    prod_mono subset_rfl (closedBall_subset_ball (by linarith))
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc := hC.uniformContinuousOn_of_continuous (hΦ.mono hCs)
  have hcont0 : ContinuousOn (fun z => Φ (z, 0)) (closedBall (0 : ℂ) 1) :=
    hΦ.comp (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, by simpa using hr⟩)
  obtain ⟨m, hm, hmO⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hcont0).exists_thickening_subset_open hO (by rintro _ ⟨z, hz, rfl⟩; exact hne z hz)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc _ hm
  refine ⟨min δ (r / 2), lt_min hδ (by linarith), (min_le_right _ _).trans (by linarith), ?_⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hw' : ‖w‖ < min δ (r / 2) := by simpa using hw
  have h1 : (z, w) ∈ C :=
    ⟨hz, by rw [mem_closedBall_zero_iff]; exact hw'.le.trans (min_le_right _ _)⟩
  have h2 : (z, (0 : V 1)) ∈ C := ⟨hz, by simp; linarith⟩
  have hd : dist (z, w) (z, (0 : V 1)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
    exact lt_of_lt_of_le hw' (min_le_left _ _)
  exact hmO (mem_thickening_iff.2 ⟨_, ⟨z, hz, rfl⟩, hδ' _ h1 _ h2 hd⟩)

lemma exists_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ χ : V 1 → V 1, ContDiff ℝ ∞ χ ∧ (∀ w, χ w ∈ ball (0 : V 1) ρ) ∧
      ∀ w, ‖w‖ ≤ ρ / 4 → χ w = w := by
  let b : ContDiffBump (0 : V 1) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  refine ⟨fun w => b w • w, b.contDiff.smul contDiff_id, fun w => ?_, fun w hw => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases h : ‖w‖ < ρ / 2
    · calc b w * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact b.le_one
        _ < ρ := by linarith
    · rw [b.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 h)]
      simpa using hρ
  · show b w • w = w
    rw [b.one_of_mem_closedBall (by simpa using hw), one_smul]

/-! ### The integrand with derivatives within the closed disk -/

variable (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (ρ : ℝ)

abbrev SΦ : Set (ℂ × V 1) := closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) ρ

abbrev T3 : Set (ℂ × V 1 × L1) := closedBall (0 : ℂ) 1 ×ˢ (ball (0 : V 1) ρ ×ˢ univ)

lemma uniqueDiffOn_SΦ : UniqueDiffOn ℝ (SΦ ρ) :=
  UniqueDiffOn.prod uniqueDiffOn_cb (isOpen_ball (x := (0 : V 1)) (ε := ρ)).uniqueDiffOn

lemma uniqueDiffOn_T3 : UniqueDiffOn ℝ (T3 ρ) :=
  UniqueDiffOn.prod uniqueDiffOn_cb
    (UniqueDiffOn.prod (isOpen_ball (x := (0 : V 1)) (ε := ρ)).uniqueDiffOn uniqueDiffOn_univ)

/-- `chartDbarPoint` with the derivative of `Φ` taken within `SΦ ρ`. -/
def ptW (q : ℂ × V 1 × L1) : V 1 :=
  fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1) (1, 0) +
    fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1) (0, continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2 1) +
    J (Φ (q.1, q.2.1)) (fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1) (Complex.I, 0) +
      fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1)
        (0, continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2 Complex.I))

variable {Φ J ρ}

lemma contDiffOn_ptW (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ)) {O : Set (V 1)} (hJ : ContDiffOn ℝ ∞ J O)
    (hne : ∀ q ∈ SΦ ρ, Φ q ∈ O) : ContDiffOn ℝ ∞ (ptW Φ J ρ) (T3 ρ) := by
  have hπ : ContDiff ℝ ∞ (fun q : ℂ × V 1 × L1 => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmaps : MapsTo (fun q : ℂ × V 1 × L1 => (q.1, q.2.1)) (T3 ρ) (SΦ ρ) :=
    fun q hq => ⟨hq.1, hq.2.1⟩
  have hD : ContDiffOn ℝ ∞ (fun q : ℂ × V 1 × L1 => fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1))
      (T3 ρ) :=
    (hΦ.fderivWithin (uniqueDiffOn_SΦ ρ) (by simp)).comp hπ.contDiffOn hmaps
  have hP : ContDiff ℝ ∞
      (fun q : ℂ × V 1 × L1 => continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2) :=
    (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hJΦ : ContDiffOn ℝ ∞ (fun q : ℂ × V 1 × L1 => J (Φ (q.1, q.2.1))) (T3 ρ) :=
    hJ.comp (hΦ.comp hπ.contDiffOn hmaps) (fun q hq => hne _ (hmaps hq))
  have hv : ∀ c : ℂ, ContDiffOn ℝ ∞
      (fun q : ℂ × V 1 × L1 => ((0 : ℂ), continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2 c))
      (T3 ρ) := fun c =>
    (contDiff_const.prodMk (hP.clm_apply contDiff_const)).contDiffOn
  exact ((hD.clm_apply contDiffOn_const).add (hD.clm_apply (hv 1))).add
    (hJΦ.clm_apply ((hD.clm_apply contDiffOn_const).add (hD.clm_apply (hv Complex.I))))

lemma chartDbarPoint_eq_ptW (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ)) {q : ℂ × V 1 × L1}
    (hz : q.1 ∈ ball (0 : ℂ) 1) (hw : q.2.1 ∈ ball (0 : V 1) ρ) :
    chartDbarPoint Φ J q = ptW Φ J ρ q := by
  have hmem : SΦ ρ ∈ 𝓝 (q.1, q.2.1) :=
    prod_mem_nhds (closedBall_mem_nhds_of_mem hz) (isOpen_ball.mem_nhds hw)
  have hd : HasFDerivAt Φ (fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1)) (q.1, q.2.1) := by
    rw [fderivWithin_of_mem_nhds hmem]
    exact ((hΦ.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
  have hz' : fderiv ℝ (fun z => Φ (z, q.2.1)) q.1 =
      (fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1)).comp (ContinuousLinearMap.inl ℝ ℂ (V 1)) :=
    (hd.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2.1)).fderiv
  have hw' : fderiv ℝ (fun w => Φ (q.1, w)) q.2.1 =
      (fderivWithin ℝ Φ (SΦ ρ) (q.1, q.2.1)).comp (ContinuousLinearMap.inr ℝ ℂ (V 1)) :=
    (hd.comp q.2.1 (hasFDerivAt_prodMk_right q.1 q.2.1)).fderiv
  simp only [chartDbarPoint, ptW, hz', hw', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]

lemma fderiv_chartDbarPoint_eq (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ)) {q : ℂ × V 1 × L1}
    (hz : q.1 ∈ ball (0 : ℂ) 1) (hw : q.2.1 ∈ ball (0 : V 1) ρ) :
    fderiv ℝ (chartDbarPoint Φ J) q = fderivWithin ℝ (ptW Φ J ρ) (T3 ρ) q := by
  have hO : IsOpen (ball (0 : ℂ) 1 ×ˢ (ball (0 : V 1) ρ ×ˢ (univ : Set L1))) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_univ)
  have hqO : q ∈ ball (0 : ℂ) 1 ×ˢ (ball (0 : V 1) ρ ×ˢ (univ : Set L1)) := ⟨hz, hw, trivial⟩
  have heq : chartDbarPoint Φ J =ᶠ[𝓝 q] ptW Φ J ρ :=
    Filter.eventually_of_mem (hO.mem_nhds hqO) fun q' hq' =>
      chartDbarPoint_eq_ptW hΦ hq'.1 hq'.2.1
  rw [heq.fderiv_eq, fderivWithin_of_mem_nhds]
  exact Filter.mem_of_superset (hO.mem_nhds hqO) (prod_mono ball_subset_closedBall subset_rfl)

/-! ### The bilinear second-derivative term -/

abbrev L2 := ℂ [×2]→L[ℝ] V 1

/-- `L(L1, V 1)`, with its normed instances cached (instance search for bounded continuous
functions into it otherwise fails). -/
abbrev W21 := L1 →L[ℝ] V 1

instance (priority := high) instNACGW21 : NormedAddCommGroup W21 :=
  inferInstanceAs (NormedAddCommGroup (L1 →L[ℝ] V 1))

instance (priority := high) instNSW21 : NormedSpace ℝ W21 :=
  inferInstanceAs (NormedSpace ℝ (L1 →L[ℝ] V 1))

/-- `B2 M Q = (M ∘ D_left Q)` read as a 1-multilinear map. -/
def B2 : W21 →L[ℝ] L2 →L[ℝ] L1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (M : W21) (Q : L2) =>
        (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
          (M.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q)))
      (fun M M' Q => by simp [ContinuousLinearMap.add_comp])
      (fun c M Q => by simp [ContinuousLinearMap.smul_comp])
      (fun M Q Q' => by simp [ContinuousLinearMap.comp_add])
      (fun c M Q => by simp [ContinuousLinearMap.comp_smul]))
    1 (fun M Q => by
      simp only [LinearMap.mk₂_apply, LinearIsometryEquiv.norm_map, one_mul]
      calc _ ≤ ‖M‖ * ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q‖ :=
            M.opNorm_comp_le _
        _ = ‖M‖ * ‖Q‖ := by rw [LinearIsometryEquiv.norm_map])

lemma B2_apply (M : W21) (Q : L2) :
    B2 M Q = (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
      (M.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q)) := rfl

def inrl : V 1 →L[ℝ] ℂ × V 1 × L1 :=
  (ContinuousLinearMap.inr ℝ ℂ (V 1 × L1)).comp (ContinuousLinearMap.inl ℝ (V 1) L1)

def inrr : L1 →L[ℝ] ℂ × V 1 × L1 :=
  (ContinuousLinearMap.inr ℝ ℂ (V 1 × L1)).comp (ContinuousLinearMap.inr ℝ (V 1) L1)

lemma jet_split (D : ℂ × V 1 × L1 →L[ℝ] V 1) (P : L1) (Q : L2) :
    (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
      (D.comp ((ContinuousLinearMap.id ℝ ℂ).prod
        ((continuousMultilinearCurryFin1 ℝ ℂ (V 1) P).prod
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q)))) =
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
        (D.comp (ContinuousLinearMap.inl ℝ ℂ (V 1 × L1)) +
          (D.comp inrl).comp (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P)) + B2 (D.comp inrr) Q := by
  rw [B2_apply, ← map_add]
  congr 1
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, inrl, inrr,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

/-! ### The cut-off integrands -/

variable (Φ J ρ) (χ : V 1 → V 1)

def cut (q : ℂ × (V 1 × L1)) : ℂ × V 1 × L1 := (q.1, χ q.2.1, q.2.2)

def Ψd (q : ℂ × (V 1 × L1)) : ℂ × V 1 × L1 →L[ℝ] V 1 :=
  fderivWithin ℝ (ptW Φ J ρ) (T3 ρ) (cut χ q)

def Ψ0 (q : ℂ × (V 1 × L1)) : V 1 := ptW Φ J ρ (cut χ q)

def Ψ1 (q : ℂ × (V 1 × L1)) : L1 :=
  (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
    ((Ψd Φ J ρ χ q).comp (ContinuousLinearMap.inl ℝ ℂ (V 1 × L1)) +
      ((Ψd Φ J ρ χ q).comp inrl).comp (continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2))

def Ψ2 (q : ℂ × (V 1 × L1)) : W21 := (Ψd Φ J ρ χ q).comp inrr

variable {Φ J ρ χ}

lemma contDiff_cut (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (cut χ) :=
  contDiff_fst.prodMk ((hχ.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))

lemma mapsTo_cut (hχb : ∀ w, χ w ∈ ball (0 : V 1) ρ) :
    MapsTo (cut χ) (closedBall (0 : ℂ) 1 ×ˢ univ) (T3 ρ) :=
  fun q hq => ⟨hq.1, hχb _, trivial⟩

section smooth

variable (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ)) {O : Set (V 1)} (hJ : ContDiffOn ℝ ∞ J O)
  (hne : ∀ q ∈ SΦ ρ, Φ q ∈ O) (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ w, χ w ∈ ball (0 : V 1) ρ)
include hΦ hJ hne hχ hχb

lemma contDiffOn_Ψ0 : ContDiffOn ℝ ∞ (Ψ0 Φ J ρ χ) (closedBall (0 : ℂ) 1 ×ˢ univ) :=
  (contDiffOn_ptW hΦ hJ hne).comp (contDiff_cut hχ).contDiffOn (mapsTo_cut hχb)

lemma contDiffOn_Ψd : ContDiffOn ℝ ∞ (Ψd Φ J ρ χ) (closedBall (0 : ℂ) 1 ×ˢ univ) :=
  ((contDiffOn_ptW hΦ hJ hne).fderivWithin (uniqueDiffOn_T3 ρ) (by simp)).comp
    (contDiff_cut hχ).contDiffOn (mapsTo_cut hχb)

lemma contDiffOn_Ψ1 : ContDiffOn ℝ ∞ (Ψ1 Φ J ρ χ) (closedBall (0 : ℂ) 1 ×ˢ univ) := by
  have hd := contDiffOn_Ψd hΦ hJ hne hχ hχb
  have hP : ContDiff ℝ ∞
      (fun q : ℂ × (V 1 × L1) => continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2) :=
    (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm.contDiff.comp_contDiffOn
    ((hd.clm_comp contDiffOn_const).add ((hd.clm_comp contDiffOn_const).clm_comp hP.contDiffOn))

lemma contDiffOn_Ψ2 : ContDiffOn ℝ ∞ (Ψ2 Φ J ρ χ) (closedBall (0 : ℂ) 1 ×ˢ univ) :=
  (contDiffOn_Ψd hΦ hJ hne hχ hχb).clm_comp contDiffOn_const

end smooth

end DNG

end

end FiniteEnergyPlane

/-!
# D-N glue, layer 2: multiplication `C_b × L⁴ → L⁴` (as in the Q-N glue)
-/


noncomputable section

namespace FiniteEnergyPlane

namespace DNG

universe u v

variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] {μ : Measure X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma memLp_mul (B : G →L[ℝ] E →L[ℝ] F) (f : X →ᵇ G) (g : Lp E p μ) :
    MemLp (fun x => B (f x) (g x)) p μ :=
  (Lp.memLp g).of_le_mul (c := ‖B‖ * ‖f‖)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((B.continuous.comp f.continuous).aestronglyMeasurable).prodMk (Lp.aestronglyMeasurable g)))
    (ae_of_all _ fun x => (B.le_opNorm₂ (f x) (g x)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg B)) (norm_nonneg _)))

/-- The product as an `Lᵖ` class. -/
def mulLpAux (B : G →L[ℝ] E →L[ℝ] F) (f : X →ᵇ G) (g : Lp E p μ) : Lp F p μ :=
  (memLp_mul B f g).toLp _

lemma coeFn_mulLpAux (B : G →L[ℝ] E →L[ℝ] F) (f : X →ᵇ G) (g : Lp E p μ) :
    mulLpAux B f g =ᵐ[μ] fun x => B (f x) (g x) :=
  MemLp.coeFn_toLp _

def mulLpL (B : G →L[ℝ] E →L[ℝ] F) : (X →ᵇ G) →ₗ[ℝ] Lp E p μ →ₗ[ℝ] Lp F p μ :=
  LinearMap.mk₂ ℝ (mulLpAux (μ := μ) B)
    (fun f₁ f₂ g => by
      apply Lp.ext
      filter_upwards [coeFn_mulLpAux B (f₁ + f₂) g, coeFn_mulLpAux B f₁ g, coeFn_mulLpAux B f₂ g,
        Lp.coeFn_add (mulLpAux B f₁ g) (mulLpAux B f₂ g)] with x h h₁ h₂ h₃
      rw [h, h₃, Pi.add_apply, h₁, h₂]; simp)
    (fun c f g => by
      apply Lp.ext
      filter_upwards [coeFn_mulLpAux B (c • f) g, coeFn_mulLpAux B f g,
        Lp.coeFn_smul c (mulLpAux B f g)] with x h h₁ h₂
      rw [h, h₂, Pi.smul_apply, h₁]; simp)
    (fun f g₁ g₂ => by
      apply Lp.ext
      filter_upwards [coeFn_mulLpAux B f (g₁ + g₂), coeFn_mulLpAux B f g₁, coeFn_mulLpAux B f g₂,
        Lp.coeFn_add (mulLpAux B f g₁) (mulLpAux B f g₂), Lp.coeFn_add g₁ g₂]
        with x h h₁ h₂ h₃ h₄
      rw [h, h₃, Pi.add_apply, h₁, h₂, h₄, Pi.add_apply, map_add])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [coeFn_mulLpAux B f (c • g), coeFn_mulLpAux B f g,
        Lp.coeFn_smul c (mulLpAux B f g), Lp.coeFn_smul c g] with x h h₁ h₂ h₃
      rw [h, h₂, Pi.smul_apply, h₁, h₃, Pi.smul_apply, map_smul])

/-- The multiplication operator `C_b × Lᵖ → Lᵖ`, of norm `≤ ‖B‖`. -/
def mulLp (B : G →L[ℝ] E →L[ℝ] F) : (X →ᵇ G) →L[ℝ] Lp E p μ →L[ℝ] Lp F p μ :=
  (mulLpL B).mkContinuous₂ ‖B‖ (fun f g => by
    show ‖mulLpAux B f g‖ ≤ _
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_mulLpAux B f g] with x h
    rw [h]
    exact (B.le_opNorm₂ (f x) (g x)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg B)) (norm_nonneg _)))

lemma coeFn_mulLp (B : G →L[ℝ] E →L[ℝ] F) (f : X →ᵇ G) (g : Lp E p μ) :
    mulLp (μ := μ) B f g =ᵐ[μ] fun x => B (f x) (g x) :=
  coeFn_mulLpAux B f g

end DNG

end FiniteEnergyPlane

/-!
# D-N glue, layer 3: a smooth map agreeing with `chartDbarMap` on small jets

`G x = (N₀(U x), N₁(U x) + B₂(N₂(U x), x₃))` in `L⁴`, with `U` the continuous representative
(f763f061) and `N_i` the superposition operators of the cut-off integrands (aab1f42c, e138c033).
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

namespace DNG

open DNU

instance : FiniteDimensional ℝ L1 :=
  LinearEquiv.finiteDimensional (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm.toLinearEquiv

lemma diskLpOrZero_of_ae {X : Type*} [NormedAddCommGroup X] {f : ℂ → X} (g : DiskLp X)
    (h : f =ᵐ[diskMeasure] g) : diskLpOrZero f = g := by
  have hm : MemLp f 4 diskMeasure := (Lp.memLp g).ae_eq h.symm
  rw [diskLpOrZero_eq hm]
  exact Lp.ext (hm.coeFn_toLp.trans h)

lemma exists_N {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : ℂ × (V 1 × L1) → F)
    (hΨ : ContDiffOn ℝ ∞ Ψ (closedBall (0 : ℂ) 1 ×ˢ univ)) :
    ∃ N : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ F), ContDiff ℝ ∞ N ∧ ∀ u x, N u x = Ψ (rt x, u x) := by
  obtain ⟨h1, h2, h3⟩ := Nemytskii.iteratedFDeriv_bounds_of_contDiffOn_prod_univ Ψ
    (closedBall 0 1) (isCompact_closedBall 0 1) uniqueDiffOn_cb hΨ rt continuous_rt rt_mem
  exact Nemytskii.exists_contDiff_superposition (fun x a => Ψ (rt x, a)) h1 h2 h3

/-! ### The pointwise identity -/

lemma pt_id {Φ : ℂ × V 1 → V 1} {J : V 1 → V 1 →L[ℝ] V 1} {ρ : ℝ} {χ : V 1 → V 1}
    (hρ : 0 < ρ) (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ)) (hχid : ∀ w, ‖w‖ ≤ ρ / 4 → χ w = w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {w : V 1} (hw : ‖w‖ ≤ ρ / 4) (P : L1) (Q : L2) :
    (chartDbarJet Φ J z w P Q).1 = Ψ0 Φ J ρ χ (z, (w, P)) ∧
      (chartDbarJet Φ J z w P Q).2 = Ψ1 Φ J ρ χ (z, (w, P)) + B2 (Ψ2 Φ J ρ χ (z, (w, P))) Q := by
  have hcut : cut χ (z, (w, P)) = (z, w, P) := by simp [cut, hχid _ hw]
  have hwb : w ∈ ball (0 : V 1) ρ := by rw [mem_ball_zero_iff]; linarith
  constructor
  · show chartDbarPoint Φ J (z, w, P) = ptW Φ J ρ (cut χ (z, (w, P)))
    rw [hcut]
    exact chartDbarPoint_eq_ptW (q := (z, w, P)) hΦ hz hwb
  · show (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
        ((fderiv ℝ (chartDbarPoint Φ J) (z, w, P)).comp ((ContinuousLinearMap.id ℝ ℂ).prod
          ((continuousMultilinearCurryFin1 ℝ ℂ (V 1) P).prod
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q)))) = _
    rw [fderiv_chartDbarPoint_eq (q := (z, w, P)) hΦ hz hwb, jet_split]
    simp only [Ψ1, Ψ2, Ψd, hcut]

/-! ### The smooth map -/

def tL0 : (ℂ →ᵇ V 1) →L[ℝ] DiskLp (V 1) := BoundedContinuousFunction.toLp 4 diskMeasure ℝ

def tL1 : (ℂ →ᵇ L1) →L[ℝ] DiskLp L1 := BoundedContinuousFunction.toLp 4 diskMeasure ℝ

def Mul : (ℂ →ᵇ W21) →L[ℝ] DiskLp L2 →L[ℝ] DiskLp L1 :=
  mulLp (μ := diskMeasure) (p := 4) (X := ℂ) (G := W21) (E := L2) (F := L1) B2

lemma Mul_ae (f : ℂ →ᵇ W21) (g : DiskLp L2) :
    (Mul f g : ℂ → L1) =ᵐ[diskMeasure] fun z => B2 (f z) (g z) :=
  coeFn_mulLp (μ := diskMeasure) (p := 4) (G := W21) (E := L2) (F := L1) B2 f g

lemma tL1_ae (f : ℂ →ᵇ L1) : (tL1 f : ℂ → L1) =ᵐ[diskMeasure] f :=
  BoundedContinuousFunction.coeFn_toLp (E := L1) (4 : ℝ≥0∞) diskMeasure ℝ f

def sQ (e : ℂ → V 1) (c₀ : ℝ → ℂ) : diskW2p e c₀ →L[ℝ] DiskLp L2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (diskW2p e c₀).subtypeL)

lemma sQ_apply {e : ℂ → V 1} {c₀ : ℝ → ℂ} (x : diskW2p e c₀) :
    sQ e c₀ x = (x : DiskJet2).2.2 := rfl

def Gfun {e : ℂ → V 1} {c₀ : ℝ → ℂ} (N0 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ V 1))
    (N1 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ L1)) (N2 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ W21))
    (U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × L1)) (x : diskW2p e c₀) : DiskJet1 :=
  (tL0 (N0 (U x)), tL1 (N1 (U x)) + Mul (N2 (U x)) (sQ e c₀ x))

lemma contDiff_Gfun {e : ℂ → V 1} {c₀ : ℝ → ℂ} {N0 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ V 1)}
    {N1 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ L1)} {N2 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ W21)}
    (h0 : ContDiff ℝ ∞ N0) (h1 : ContDiff ℝ ∞ N1) (h2 : ContDiff ℝ ∞ N2)
    (U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × L1)) : ContDiff ℝ ∞ (Gfun N0 N1 N2 U) := by
  have hU : ContDiff ℝ ∞ U := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := diskW2p e c₀) (F := ℂ →ᵇ V 1 × L1) (n := ∞) U
  have a0 : ContDiff ℝ ∞ (fun x => tL0 (N0 (U x))) := tL0.contDiff.comp (h0.comp hU)
  have c1 : ContDiff ℝ ∞ tL1 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ →ᵇ L1)
    (F := DiskLp L1) (n := ∞) tL1
  have c2 : ContDiff ℝ ∞ Mul := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ →ᵇ W21)
    (F := DiskLp L2 →L[ℝ] DiskLp L1) (n := ∞) Mul
  have a1 : ContDiff ℝ ∞ (fun x => tL1 (N1 (U x))) := c1.comp (h1.comp hU)
  have a2 : ContDiff ℝ ∞ (fun x => Mul (N2 (U x))) := c2.comp (h2.comp hU)
  have a3 : ContDiff ℝ ∞ (sQ e c₀) := (sQ e c₀).contDiff
  exact a0.prodMk (a1.add (a2.clm_apply a3))

lemma chartDbarMap_eq_Gfun {Φ : ℂ × V 1 → V 1} {J : V 1 → V 1 →L[ℝ] V 1} {ρ : ℝ}
    {χ : V 1 → V 1} (hρ : 0 < ρ) (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ))
    (hχid : ∀ w, ‖w‖ ≤ ρ / 4 → χ w = w) {e : ℂ → V 1} {c₀ : ℝ → ℂ}
    {N0 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ V 1)} {N1 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ L1)}
    {N2 : (ℂ →ᵇ V 1 × L1) → (ℂ →ᵇ W21)}
    (h0 : ∀ u x, N0 u x = Ψ0 Φ J ρ χ (rt x, u x)) (h1 : ∀ u x, N1 u x = Ψ1 Φ J ρ χ (rt x, u x))
    (h2 : ∀ u x, N2 u x = Ψ2 Φ J ρ χ (rt x, u x))
    (U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × L1))
    (hU : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure,
      U x z = ((x : DiskJet2).1 z, (x : DiskJet2).2.1 z))
    (x : diskW2p e c₀) (hx : ∀ z, ‖(U x z).1‖ ≤ ρ / 4) :
    chartDbarMap Φ J x = Gfun N0 N1 N2 U x := by
  have hb : ∀ᵐ z ∂diskMeasure, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  set X : DiskJet2 := (x : DiskJet2) with hX
  have key : ∀ᵐ z ∂diskMeasure,
      (chartDbarJet Φ J z (X.1 z) (X.2.1 z) (X.2.2 z)).1 = N0 (U x) z ∧
      (chartDbarJet Φ J z (X.1 z) (X.2.1 z) (X.2.2 z)).2 =
        N1 (U x) z + B2 (N2 (U x) z) (X.2.2 z) := by
    filter_upwards [hU x, hb] with z hz hzb
    have hw : ‖X.1 z‖ ≤ ρ / 4 := by simpa [hz] using hx z
    have hrt : rt z = z := rt_eq (ball_subset_closedBall hzb)
    rw [h0, h1, h2, hrt, hz]
    exact pt_id hρ hΦ hχid hzb hw _ _
  refine Prod.ext ?_ ?_
  · show diskLpOrZero _ = tL0 (N0 (U x))
    refine diskLpOrZero_of_ae _ ?_
    filter_upwards [key, BoundedContinuousFunction.coeFn_toLp (E := V 1) (4 : ℝ≥0∞)
      diskMeasure ℝ (N0 (U x))] with z k1 k2
    rw [k1.1]
    exact k2.symm
  · show diskLpOrZero _ = tL1 (N1 (U x)) + Mul (N2 (U x)) (sQ e c₀ x)
    refine diskLpOrZero_of_ae _ ?_
    filter_upwards [key, Lp.coeFn_add (tL1 (N1 (U x))) (Mul (N2 (U x)) (sQ e c₀ x)),
      tL1_ae (N1 (U x)), Mul_ae (N2 (U x)) (sQ e c₀ x)] with z k1 k2 k3 k4
    have k5 : (Mul (N2 (U x)) (sQ e c₀ x) : ℂ → L1) z = B2 (N2 (U x) z) (X.2.2 z) := k4
    exact k1.2.trans ((congrArg₂ (· + ·) k3.symm k5.symm).trans k2.symm)

/-- A continuous map into bounded continuous functions vanishing at `0` is uniformly small near `0`. -/
lemma exists_small {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (U : X → (ℂ →ᵇ Y))
    (hU : Continuous U) (h0 : U 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ x, ‖x‖ < δ → ∀ z, ‖U x z‖ < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x := 0)) ρ hρ
  refine ⟨δ, hδ, fun x hx z => ?_⟩
  have a := h (x := x) (by rwa [dist_zero_right])
  rw [h0, dist_zero_right] at a
  exact ((U x).norm_coe_le_norm z).trans_lt a

end DNG

open DNG DNU in
theorem exists_contDiffOn_chartDbarMap_aux (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun x : diskW2p e c₀ => chartDbarMap Φ J (x : DiskJet2))
      (ball 0 δ) := by
  obtain ⟨ρ, hρ, hρr, hne⟩ := exists_radius hr hΦ.continuousOn hO hΦO
  have hΦ' : ContDiffOn ℝ ∞ Φ (SΦ ρ) := hΦ.mono (prod_mono subset_rfl (ball_subset_ball hρr))
  obtain ⟨χ, hχ, hχb, hχid⟩ := exists_cutoff hρ
  obtain ⟨N0, c0, h0⟩ := exists_N _ (contDiffOn_Ψ0 hΦ' hJ hne hχ hχb)
  obtain ⟨N1, c1, h1⟩ := exists_N _ (contDiffOn_Ψ1 hΦ' hJ hne hχ hχb)
  obtain ⟨N2, c2, h2⟩ := exists_N (F := W21) _ (contDiffOn_Ψ2 hΦ' hJ hne hχ hχb)
  obtain ⟨U, hU⟩ := exists_clm_boundedContinuous_rep_diskW2p e c₀
  obtain ⟨δ, hδ, hUδ⟩ := exists_small (fun x => U x) U.continuous U.map_zero
    (ρ := ρ / 4) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  refine (contDiff_Gfun c0 c1 c2 U).contDiffOn.congr fun x hx => ?_
  refine chartDbarMap_eq_Gfun hρ hΦ' hχid h0 h1 h2 U hU x fun z => ?_
  exact (norm_fst_le _).trans (hUδ x (mem_ball_zero_iff.1 hx) z).le

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ O) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun x : diskW2p e c₀ => chartDbarMap Φ J (x : DiskJet2))
      (ball 0 δ) :=
  exists_contDiffOn_chartDbarMap_aux e c₀ Φ r hr hΦ J O hO hJ hΦO
