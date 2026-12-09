-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-09T21:52:33.944085+00:00
-- url     : https://prove2.me/submissions/bb33bc9b-9b46-4a17-9c1c-9a40c7c517de

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Theorems.hex_95.hex_b4.Thm_FiniteEnergyPlane_exists_contDiffOn_chartDbarMap
import Theorems.hex_6d.hex_cc.Thm_FiniteEnergyPlane_exists_chartDbarMap_diskJet2_eq
import Theorems.hex_56.hex_bb.Thm_FiniteEnergyPlane_exists_chartDbarMap_mem_diskW1p
import Theorems.hex_58.hex_48.Thm_FiniteEnergyPlane_contDiffOn_of_linearIsometry_comp
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff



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
# D-N: the chart Cauchy–Riemann operator is smooth near `0` and vanishes at `0`
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DNG

open DNU

lemma iter_one_eq (g : ℂ → V 1) (z : ℂ) :
    iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm (fderiv ℝ g z) := by
  ext m : 1
  rw [iteratedFDeriv_one_apply]
  rfl

lemma diskLpOrZero_zero {X : Type*} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, f z = 0) : diskLpOrZero f = 0 := by
  have h : f =ᵐ[diskMeasure] (fun _ => (0 : X)) := ae_restrict_of_forall_mem measurableSet_ball hf
  have hm : MemLp f 4 diskMeasure := MemLp.zero'.ae_eq h.symm
  rw [diskLpOrZero_eq hm]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (hm.coeFn_toLp.trans h)

set_option maxHeartbeats 1000000 in
lemma chartDbarMap_zero {Φ : ℂ × V 1 → V 1} {ρ : ℝ} (hρ : 0 < ρ) (hΦ : ContDiffOn ℝ ∞ Φ (SΦ ρ))
    {J : V 1 → V 1 →L[ℝ] V 1} {O : Set (V 1)} (hJ : ContDiffOn ℝ ∞ J O)
    (hne : ∀ q ∈ SΦ ρ, Φ q ∈ O) {u₀ : ℂ → V 1}
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z)
    (hu : ∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ J u₀ z = 0) :
    chartDbarMap Φ J 0 = 0 := by
  obtain ⟨g, -, hgz, hgj⟩ := exists_chartDbarMap_diskJet2_eq Φ ρ hΦ J O hJ hne 0
    contDiffOn_const (fun z _ => by simpa using hρ)
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 := by
    intro z hz
    have hev : (fun z => Φ (z, 0)) =ᶠ[𝓝 z] u₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun z' hz' =>
        hΦ0 z' (ball_subset_closedBall hz')
    have hi : iteratedFDeriv ℝ 1 (0 : ℂ → V 1) z = 0 := by
      rw [iter_one_eq, fderiv_zero]; simp
    have h := hu z hz
    rw [JHolomorphic.dbarJ] at h
    rw [hgz z hz, hi]
    simp only [chartDbarPoint, Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply, add_zero]
    rw [hev.fderiv_eq, hΦ0 z (ball_subset_closedBall hz)]
    exact h
  rw [jet2_zero] at hgj
  rw [hgj]
  refine Prod.ext (diskLpOrZero_zero hg0) (diskLpOrZero_zero fun z hz => ?_)
  have hev : g =ᶠ[𝓝 z] (0 : ℂ → V 1) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hg0
  rw [iter_one_eq, hev.fderiv_eq, fderiv_zero]
  simp

end DNG

set_option maxHeartbeats 1000000 in
open DNG DNU in
theorem contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (z₀ : ℂ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z) :
    ∃ ε > 0, ContDiffOn ℝ ∞ (chartDbarOp e c₀ Φ (Jtilde H J₀)) (ball 0 ε) ∧
      chartDbarOp e c₀ Φ (Jtilde H J₀) 0 = 0 := by
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hJ : ContDiffOn ℝ ∞ (Jtilde H J₀) {y | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH J₀ hJ₀.1
  have hΦO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ∈ {y : V 1 | y ≠ 0} := fun z hz => by
    rw [hΦ0 z hz]; exact hu₀.1.2.2.1 z (by simpa using hz)
  obtain ⟨δ₁, hδ₁, hF⟩ := exists_contDiffOn_chartDbarMap e c₀ Φ r hr hΦ _ _ hO hJ hΦO
  obtain ⟨δ₂, hδ₂, hM⟩ := exists_chartDbarMap_mem_diskW1p e c₀ Φ r hr hΦ _ _ hO hJ hΦO
  obtain ⟨ρ, hρ, hρr, hne⟩ := exists_radius hr hΦ.continuousOn hO hΦO
  have hz : chartDbarMap Φ (Jtilde H J₀) 0 = 0 :=
    chartDbarMap_zero hρ (hΦ.mono (prod_mono subset_rfl (ball_subset_ball hρr))) hJ hne hΦ0
      fun z hz => (hu₀.1.2.2.2.1 z (by simpa using hz)).2
  have hop : ∀ x : diskW2p e c₀, ‖x‖ < δ₂ →
      ((chartDbarOp e c₀ Φ (Jtilde H J₀) x : diskW1p) : DiskJet1) =
        chartDbarMap Φ (Jtilde H J₀) (x : DiskJet2) := fun x hx => by
    rw [chartDbarOp, dif_pos (hM x hx)]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · haveI : CompleteSpace diskW1p :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    refine contDiffOn_of_linearIsometry_comp diskW1p.subtypeₗᵢ isOpen_ball ?_
    refine (hF.mono (ball_subset_ball (min_le_left _ _))).congr fun x hx => ?_
    exact hop x ((mem_ball_zero_iff.1 hx).trans_le (min_le_right _ _))
  · refine Subtype.ext ?_
    rw [hop 0 (by simpa using hδ₂)]
    exact hz

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z) :
    ∃ ε > 0, ContDiffOn ℝ ∞ (chartDbarOp e c₀ Φ (Jtilde H J₀)) (ball 0 ε) ∧
      chartDbarOp e c₀ Φ (Jtilde H J₀) 0 = 0 :=
  contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk_aux H hH e z₀ J₀ hJ₀ u₀ hu₀ c₀ Φ r hr hΦ hΦ0
