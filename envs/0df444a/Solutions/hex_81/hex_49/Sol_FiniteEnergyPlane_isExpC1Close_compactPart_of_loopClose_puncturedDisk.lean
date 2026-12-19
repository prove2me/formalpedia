-- Prove2me | solution 1 for FiniteEnergyPlane.isExpC1Close_compactPart_of_loopClose_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:41:52.553765+00:00
-- url     : https://prove2.me/submissions/b9f73fd0-ad82-479a-bb12-4e5054b803cc

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Theorems.hex_92.hex_ae.Thm_FiniteEnergyPlane_tendstoUniformlyOn_of_dist_symplCoord_lt
import Theorems.hex_96.hex_33.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
import Theorems.hex_45.hex_c0.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_41.hex_d2.Thm_FiniteEnergyPlane_tendsto_fderivWithin_closedBall_of_totallyReal_boundary
import Mathlib.Topology.Instances.Real.Lemmas



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

/-- The real-linear map `q ↦ -2π (q.1 + i q.2)`. -/
def midLc : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem midLc_apply (q : ℝ × ℝ) : midLc q = -(2 * π : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  simp [midLc]
  ring

theorem midLc_add (q c : ℝ × ℝ) :
    Complex.exp (midLc (q + c)) = Complex.exp (midLc q) * Complex.exp (midLc c) := by
  rw [map_add, Complex.exp_add]

theorem mid_cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (midLc q) := by
  rw [midLc_apply]
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mid_norm_cyl (q : ℝ × ℝ) : ‖Complex.exp (midLc q)‖ = Real.exp (-(2 * π * q.1)) := by
  rw [Complex.norm_exp, midLc_apply]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
  norm_num

theorem mid_hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => z + Complex.exp (midLc q))
      (Complex.exp (midLc q) • midLc) q := by
  have h := (midLc.hasFDerivAt (x := q)).cexp
  simpa using h.const_add z

theorem mid_fderiv_endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ)
    (hd : DifferentiableAt ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))) :
    fderiv ℝ (endCoord H u z) q =
      (fderiv ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))).comp
        (Complex.exp (midLc q) • midLc) := by
  have he : endCoord H u z = (fun y => symplCoord H (u y)) ∘
      (fun q : ℝ × ℝ => z + Complex.exp (midLc q)) := by
    funext q'
    simp only [endCoord, Function.comp_apply, mid_cyl_eq]
  rw [he]
  exact (hd.hasFDerivAt.comp q (mid_hasFDerivAt_cyl z q)).fderiv

theorem mid_endCoord_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) :
    endCoord H u z q = symplCoord H (u (z + Complex.exp (midLc q))) := by
  simp only [endCoord, mid_cyl_eq]

/-- `y ↦ (aCoord y, proj y)` is smooth on `y ≠ 0` and inverted by `(a, x) ↦ e^{2a} x`. -/
theorem mid_symplCoord (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} ∧
      ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  refine ⟨ha.prodMk hp, fun y hy => ?_⟩
  exact ((hrep y hy).2).symm

theorem mid_continuous_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun x : (ℂ →L[ℝ] F) × ℂ => x.1.comp (x.2 • midLc) :=
  continuous_fst.clm_comp (continuous_snd.smul continuous_const)

end

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The half-disk `{|z| < 1, Im z ≥ 0}`. -/
abbrev aprD : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}

abbrev aprD0 : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

theorem aprD0_open : IsOpen aprD0 :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem aprD_convex : Convex ℝ aprD := by
  have h1 : aprD = ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by
    ext z; simp [aprD]
  rw [h1]
  exact (convex_ball _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)

theorem aprD_unique : UniqueDiffOn ℝ aprD := by
  refine uniqueDiffOn_convex aprD_convex ⟨Complex.I / 2, ?_⟩
  refine mem_interior.2 ⟨aprD0, fun z hz => ⟨hz.1, hz.2.le⟩, aprD0_open, ?_, ?_⟩
  · simp; norm_num
  · simp

theorem aprD0_nhds {z : ℂ} (hz : z ∈ aprD0) : aprD ∈ 𝓝 z :=
  Filter.mem_of_superset (aprD0_open.mem_nhds hz) fun _ hx => ⟨hx.1, hx.2.le⟩

theorem apr_hasFDerivAt_affine (a : ℂ) (c : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
      funext w; simp [Complex.real_smul]
    rw [e]
    exact (hasFDerivAt_id ζ).const_smul c
  simpa using h1.const_add a

theorem apr_fderivWithin_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (c : ℝ) (S T : Set ℂ) (hS : UniqueDiffOn ℝ S) (ζ : ℂ) (hζ : ζ ∈ S)
    (hm : MapsTo (fun ζ : ℂ => a + (c : ℂ) * ζ) S T)
    (hf : DifferentiableWithinAt ℝ f T (a + (c : ℂ) * ζ)) :
    fderivWithin ℝ (fun ζ => f (a + (c : ℂ) * ζ)) S ζ =
      c • fderivWithin ℝ f T (a + (c : ℂ) * ζ) := by
  have h := hf.hasFDerivWithinAt.comp ζ (apr_hasFDerivAt_affine a c ζ).hasFDerivWithinAt hm
  rw [show (fun ζ => f (a + (c : ℂ) * ζ)) = f ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl,
    h.fderivWithin (hS ζ hζ)]
  ext v
  simp

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem aprm_unique : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩

theorem aprm_clm_comp {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter ι} {a : ι → Y →L[ℝ] Z} {b : ι → X →L[ℝ] Y} {a₀ : Y →L[ℝ] Z} {b₀ : X →L[ℝ] Y}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => (a i).comp (b i)) l (𝓝 (a₀.comp b₀)) :=
  ((continuous_fst.clm_comp continuous_snd).tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)

/-- Every point of the unit circle is `ccwLoop 1 t`. -/
theorem aprm_ccwLoop (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, ccwLoop 1 t = z := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have h2 : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  rw [ccwLoop, h2]
  have h3 := Complex.norm_mul_exp_arg_mul_I z
  rw [h1] at h3
  exact h3

theorem aprm_smooth_at (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ Γ)) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hzΓ : z ∉ (Γ : Set ℂ)) : ContDiffWithinAt ℝ ∞ u (closedBall 0 1) z :=
  (contDiffWithinAt_inter (Γ.finite_toSet.isClosed.isOpen_compl.mem_nhds hzΓ)).1 (hu z ⟨hz, hzΓ⟩)

theorem aprm_chain (H : V 1 → ℝ) (hscd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ (symplCoord H) y)
    (u : ℂ → V 1) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hne : u z ≠ 0)
    (hu : ContDiffWithinAt ℝ ∞ u (closedBall 0 1) z) :
    fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z =
      (fderiv ℝ (symplCoord H) (u z)).comp (fderivWithin ℝ u (closedBall 0 1) z) :=
  ((hscd _ hne).hasFDerivAt.comp_hasFDerivWithinAt z
    (hu.differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin (aprm_unique z hz)

set_option maxHeartbeats 800000 in
theorem isExpC1Close_compactPart_of_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∀ r : ℝ, 0 < r → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < ε' ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < ε' := by
  classical
  intro r hr ε' hε'
  set B : Set ℂ := closedBall (0 : ℂ) 1 with hBdef
  have hBu : UniqueDiffOn ℝ B := aprm_unique
  have hJ₀ : IsCompatibleXiStructure H (J p₀) := hcomp p₀ hp₀
  obtain ⟨hsc, -⟩ := mid_symplCoord H hH (J p₀) hJ₀
  have hOopen : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hscfd : ContinuousOn (fderiv ℝ (symplCoord H)) {y : V 1 | y ≠ 0} :=
    hsc.continuousOn_fderiv_of_isOpen hOopen (by simp)
  have hscd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ (symplCoord H) y := fun y hy =>
    (hsc.differentiableOn (by simp) y hy).differentiableAt (hOopen.mem_nhds hy)
  obtain ⟨hΓ₀sub, hu₀s, hu₀ne, -, -, γ, hγ⟩ := hu₀
  ---------------------------------------------------------------- the compact parameter set
  set U : Set ℂ := ball 0 ρ ∩ {z₀}ᶜ with hUdef
  have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
  have hγc : Continuous γ := by
    have h : γ = fun t => (γ t - z₀) + z₀ := by funext t; ring
    rw [h]
    exact hγ.2.1.add continuous_const
  have hγp : Function.Periodic γ 1 := fun t => by
    have := hγ.2.2.1 t
    simpa using this
  have hγU : range γ ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(hγ.1 t).1, fun h => hγ.2.2.2.1 t (sub_eq_zero.2 h)⟩
  have hγK : IsCompact (range γ) := hγp.compact_of_continuous one_ne_zero hγc
  obtain ⟨d, hd, hdU⟩ := hγK.exists_cthickening_subset_open hUo hγU
  set K : Set ℂ := cthickening d (range γ) with hKdef
  have hKc : IsCompact K := hγK.cthickening
  have hloopK : ∀ (η : ℝ) (u : ℂ → V 1), η ≤ d → (∃ c c₀ : ℝ → ℂ,
      HasDiskBoundary e z₀ (ball 0 ρ) u c ∧ HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧
        ∀ t, dist (c t) (c₀ t) < η) → ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K := by
    rintro η u hηd ⟨c, c₀, hc, hc₀, hcc⟩ z hz
    obtain ⟨t, rfl⟩ := aprm_ccwLoop z hz
    have h1 : c₀ t = γ t := he.2.2.2.1 (hc₀.1 t).1 (hγ.1 t).1 ((hc₀.1 t).2.symm.trans (hγ.1 t).2)
    refine ⟨c t, mem_cthickening_of_dist_le _ (γ t) d _ ⟨t, rfl⟩ ?_, (hc.1 t).2.symm⟩
    rw [← h1]; exact (hcc t).le.trans hηd
  ---------------------------------------------------------------- contradiction sequence
  by_contra hcon
  push_neg at hcon
  have hkpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp hσex hfar hloop z hzB hzr hfail using
    fun k : ℕ => hcon _ (hkpos k)
  choose σ hσ hends using hσex
  have hinv0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hηlim : Tendsto η atTop (𝓝 0) := squeeze_zero (fun k => (hη k).le) hηε hinv0
  have hplim : Tendsto p atTop (𝓝 p₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun k => norm_nonneg _) (fun k => ((hpp k).trans_le (hηε k)).le) hinv0)
  obtain ⟨zi, hziB, φ, hφ, hφz⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzB
  have hziΓ₀ : ∀ x ∈ Γ₀, r ≤ dist zi x := fun x hx =>
    ge_of_tendsto (hφz.dist tendsto_const_nhds)
      (Eventually.of_forall fun k => hzr _ x (Finset.mem_union_right _ hx))
  set m : ℝ := min (r / 4) (min d ε') with hmdef
  have hm : 0 < m := lt_min (by positivity) (lt_min hd hε')
  have hmr : m ≤ r / 4 := min_le_left _ _
  have hmd : m ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hmε : m ≤ ε' := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hηlim.comp hφ.tendsto_atTop).eventually
    (eventually_le_nhds hm))
  set ι : ℕ → ℕ := fun i => φ (i + N) with hιdef
  have hι : Tendsto ι atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hsmall : ∀ i, η (ι i) ≤ m := fun i => hN (i + N) (by omega)
  have hzlim : Tendsto (fun i => z (ι i)) atTop (𝓝 zi) := hφz.comp (tendsto_add_atTop_nat N)
  ---------------------------------------------------------------- the neighbourhood of `zi`
  set K' : Set ℂ := B ∩ closedBall zi (r / 2) with hK'def
  have hK'c : IsCompact K' := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hK'far : ∀ w ∈ K', ∀ x ∈ Γ₀, r / 2 ≤ dist w x := fun w hw x hx => by
    have h1 := hziΓ₀ x hx
    have h2 := mem_closedBall.1 hw.2
    have h3 := dist_triangle_left zi x w
    linarith
  have hK'Γ : ∀ i, ∀ w ∈ K', ∀ x ∈ Γ (ι i), r / 4 ≤ dist w x := by
    intro i w hw x hx
    have h1 := hK'far w hw _ (σ (ι i) ⟨x, hx⟩).2
    have h2 := hσ (ι i) ⟨x, hx⟩
    have h3 := dist_triangle w x (σ (ι i) ⟨x, hx⟩ : ℂ)
    have h4 := hsmall i
    simp only at h2
    linarith
  have hK'Γ₀n : ∀ w ∈ K', w ∉ (Γ₀ : Set ℂ) := fun w hw hx => by
    have := hK'far w hw w hx
    rw [dist_self] at this; linarith
  have hK'Γn : ∀ i, ∀ w ∈ K', w ∉ (Γ (ι i) : Set ℂ) := fun i w hw hx => by
    have := hK'Γ i w hw w hx
    rw [dist_self] at this; linarith
  have hfarK' : ∀ i, ∀ w ∈ K', dist (symplCoord H (u (ι i) w)) (symplCoord H (u₀ w)) < η (ι i) := by
    intro i w hw
    have h4 := hsmall i
    refine hfar (ι i) w hw.1 fun x hx => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · linarith [hK'Γ i w hw x hx]
    · linarith [hK'far w hw x hx]
  have hunifK' : TendstoUniformlyOn (fun i => u (ι i)) u₀ atTop K' :=
    tendstoUniformlyOn_of_dist_symplCoord_lt H hH (J p₀) hJ₀ K' hK'c u₀
      (hu₀s.continuousOn.mono fun w hw => ⟨hw.1, hK'Γ₀n w hw⟩)
      (fun w hw => hu₀ne w ⟨hw.1, hK'Γ₀n w hw⟩) _ (fun i => η (ι i)) (hηlim.comp hι)
      (Eventually.of_forall fun i w hw =>
        ⟨(hu (ι i)).2.2.1 w ⟨hw.1, hK'Γn i w hw⟩, hfarK' i w hw⟩)
  set P : Set ℂ := B ∩ ball zi (r / 2) with hPdef
  have hPK' : P ⊆ K' := fun w hw => ⟨hw.1, ball_subset_closedBall hw.2⟩
  have hziP : zi ∈ P := ⟨hziB, mem_ball_self (by positivity)⟩
  have hzP : ∀ᶠ i in atTop, z (ι i) ∈ P :=
    (hzlim.eventually (ball_mem_nhds zi (by positivity : 0 < r / 2))).mono fun i hi => ⟨hzB _, hi⟩
  have hzW : Tendsto (fun i => z (ι i)) atTop (𝓝[P] zi) := tendsto_nhdsWithin_iff.2 ⟨hzlim, hzP⟩
  have hu₀P : ContDiffOn ℝ ∞ u₀ P := hu₀s.mono fun w hw => ⟨hw.1, hK'Γ₀n w (hPK' hw)⟩
  have huP : ∀ i, ContDiffOn ℝ ∞ (u (ι i)) P := fun i =>
    (hu (ι i)).2.1.mono fun w hw => ⟨hw.1, hK'Γn i w (hPK' hw)⟩
  have hunifP := hunifK'.mono hPK'
  ---------------------------------------------------------------- convergence of the derivatives
  have hJ0ac := (jtilde_isAlmostComplexOn H hH (J p₀) hJ₀).1
  have hJνac : ∀ i, JHolomorphic.IsAlmostComplexOn (Jtilde H (J (p (ι i)))) {y | y ≠ 0} :=
    fun i => (jtilde_isAlmostComplexOn H hH _ (hcomp _ (hp _))).1
  have hconv := tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ hJ₀ (fun i => p (ι i))
    (hplim.comp hι)
  have hu₀zi : u₀ zi ≠ 0 := hu₀ne zi ⟨hziB, hK'Γ₀n zi (hPK' hziP)⟩
  have hDu : Tendsto (fun i => fderivWithin ℝ (u (ι i)) B (z (ι i))) atTop
      (𝓝 (fderivWithin ℝ u₀ B zi)) := by
    by_cases hzi1 : zi ∈ ball (0 : ℂ) 1
    · -- interior point
      set U' : Set ℂ := ball 0 1 ∩ ball zi (r / 2) with hU'def
      have hU'o : IsOpen U' := isOpen_ball.inter isOpen_ball
      have hU'P : U' ⊆ P := fun w hw => ⟨ball_subset_closedBall hw.1, hw.2⟩
      have hziU' : zi ∈ U' := ⟨hzi1, hziP.2⟩
      obtain ⟨hvs, -, hC1⟩ :=
        JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
        (Jtilde H (J p₀)) (fun i => Jtilde H (J (p (ι i)))) {y | y ≠ 0} hJ0ac hJνac hconv U' hU'o
        (fun i => u (ι i)) (fun i => ((huP i).mono hU'P).of_le (by simp))
        (fun i w hw => (hu (ι i)).2.2.2.1 w ⟨hw.1, hK'Γn i w (hPK' (hU'P hw))⟩) u₀
        (hu₀P.mono hU'P).continuousOn
        (fun w hw => hu₀ne w ⟨(hU'P hw).1, hK'Γ₀n w (hPK' (hU'P hw))⟩)
        (hunifP.mono hU'P).tendstoLocallyUniformlyOn
      have hcont : ContinuousWithinAt (fderiv ℝ u₀) U' zi :=
        hvs.continuousOn_fderiv_of_isOpen hU'o (by simp) zi hziU'
      have hzU' : ∀ᶠ i in atTop, z (ι i) ∈ U' := hzlim.eventually (hU'o.mem_nhds hziU')
      have h1 := hC1.tendsto_comp hcont hziU' (tendsto_nhdsWithin_iff.2 ⟨hzlim, hzU'⟩)
      have hnh : ∀ w ∈ U', B ∈ 𝓝 w := fun w hw =>
        Filter.mem_of_superset (isOpen_ball.mem_nhds hw.1) ball_subset_closedBall
      rw [fderivWithin_of_mem_nhds (hnh zi hziU')]
      refine h1.congr' ?_
      filter_upwards [hzU'] with i hi
      exact (fderivWithin_of_mem_nhds (hnh _ hi)).symm
    · -- boundary point
      have hziS : zi ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.1 hziB)
          (not_lt.1 fun h => hzi1 (mem_ball_zero_iff.2 h))
      obtain ⟨-, hT⟩ := tendsto_fderivWithin_closedBall_of_totallyReal_boundary (Jtilde H (J p₀))
        (fun i => Jtilde H (J (p (ι i)))) {y | y ≠ 0} hJ0ac hJνac hconv e U hUo he.1.contDiffOn
        (he.2.2.2.1.mono inter_subset_left) (fun y hy => he.2.2.2.2 y hy.1)
        (fun y hy => isCompl_range_fderiv_map_jtilde H hH (J p₀) hJ₀ e ρ he y hy.1
          (fun h => hy.2 ((hz₀.2.1 y hy.1).1 h))) K hKc hdU zi hziS (r / 2) (by positivity)
        (fun i => u (ι i)) u₀ (fun i => (huP i).of_le (by simp))
        (fun i w hw => (hu (ι i)).2.2.2.1 w
          ⟨hw.1, hK'Γn i w (hPK' ⟨ball_subset_closedBall hw.1, hw.2⟩)⟩)
        (fun i w hw => hloopK (η (ι i)) (u (ι i)) ((hsmall i).trans hmd) (hloop (ι i)) w hw.1)
        hu₀P.continuousOn hu₀zi hunifP
      exact hT.comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
        ⟨hzlim, Eventually.of_forall fun i => hzB _⟩))
  ---------------------------------------------------------------- the base disk
  have hPu : UniqueDiffOn ℝ P := hBu.inter isOpen_ball
  have hfw : ∀ w ∈ P, fderivWithin ℝ u₀ P w = fderivWithin ℝ u₀ B w := fun w hw =>
    fderivWithin_inter (isOpen_ball.mem_nhds hw.2)
  have hDu₀ : Tendsto (fun i => fderivWithin ℝ u₀ B (z (ι i))) atTop
      (𝓝 (fderivWithin ℝ u₀ B zi)) := by
    have h1 := ((hu₀P.continuousOn_fderivWithin hPu (by simp)) zi hziP).tendsto.comp hzW
    rw [hfw zi hziP] at h1
    refine h1.congr' ?_
    filter_upwards [hzP] with i hi
    exact hfw _ hi
  have hval₀ : Tendsto (fun i => u₀ (z (ι i))) atTop (𝓝 (u₀ zi)) :=
    (hu₀P.continuousOn zi hziP).tendsto.comp hzW
  have hval : Tendsto (fun i => u (ι i) (z (ι i))) atTop (𝓝 (u₀ zi)) :=
    hunifP.tendsto_comp (hu₀P.continuousOn zi hziP) hzW
  have hsca : Tendsto (fderiv ℝ (symplCoord H)) (𝓝 (u₀ zi)) (𝓝 (fderiv ℝ (symplCoord H) (u₀ zi))) :=
    hscfd.continuousAt (hOopen.mem_nhds hu₀zi)
  have hdiff := ((aprm_clm_comp (hsca.comp hval) hDu).sub
    (aprm_clm_comp (hsca.comp hval₀) hDu₀)).norm
  rw [sub_self, norm_zero] at hdiff
  obtain ⟨i, hi, hiP⟩ := ((hdiff.eventually (gt_mem_nhds hε')).and hzP).exists
  have hdist : dist (symplCoord H (u (ι i) (z (ι i)))) (symplCoord H (u₀ (z (ι i)))) < ε' :=
    (hfarK' i _ (hPK' hiP)).trans_le ((hsmall i).trans hmε)
  have hbad := hfail (ι i) hdist
  have hn := hK'Γn i _ (hPK' hiP)
  have hn₀ := hK'Γ₀n _ (hPK' hiP)
  rw [aprm_chain H hscd (u (ι i)) _ (hzB _) ((hu (ι i)).2.2.1 _ ⟨hzB _, hn⟩)
      (aprm_smooth_at (Γ (ι i)) _ (hu (ι i)).2.1 _ (hzB _) hn),
    aprm_chain H hscd u₀ _ (hzB _) (hu₀ne _ ⟨hzB _, hn₀⟩)
      (aprm_smooth_at Γ₀ _ hu₀s _ (hzB _) hn₀)] at hbad
  exact absurd hi (not_lt.2 hbad)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∀ r : ℝ, 0 < r → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < ε' ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < ε' :=
  isExpC1Close_compactPart_of_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
