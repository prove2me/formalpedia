-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarMap_mem_cylW1p_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T23:29:02.839677+00:00
-- url     : https://prove2.me/submissions/ee03129f-de41-495d-9bfd-791c238294de
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_49.hex_cd.Thm_FiniteEnergyPlane_graphDbarMap_contDiffOn_puncturedDisk
import Theorems.hex_46.hex_6d.Thm_FiniteEnergyPlane_exists_continuousOn_rep_cylW2p
import Theorems.hex_3a.hex_cd.Thm_FiniteEnergyPlane_graphDbarMap_mem_cylW1p_of_mem_span_puncturedDisk



/-!
# Kreg leaf B 639349ba: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

namespace KRB

lemma measure_compl_null (Γ₀ : Finset ℂ) :
    cylDiskMeasure Γ₀ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))ᶜ = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (t := (Γ₀ : Set ℂ)) ?_ (Γ₀.finite_toSet.measure_zero _)
  rintro z ⟨h1, h2⟩
  by_contra hz
  exact h1 ⟨h2, hz⟩

end KRB

open KRB in
set_option maxHeartbeats 1000000 in
theorem graphDbarMap_mem_cylW1p_puncturedDisk_aux (H : V 1 → ℝ)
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
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ U : Set (Λ × cylW2p Γ₀), IsOpen U ∧ ((p₀, 0) : Λ × cylW2p Γ₀) ∈ U ∧
      ∀ q ∈ U, graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀) ∈ cylW1p Γ₀ := by
  have hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1 := hu₀.1
  obtain ⟨UA, hUAo, hmA, hA⟩ := graphDbarMap_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨Ur, Cr, -, hUs, hUae⟩ := exists_continuousOn_rep_cylW2p Γ₀ hΓ
  obtain ⟨rT, hrT, c₁, hc₁, hTS⟩ := graphDbarMap_mem_cylW1p_of_mem_span_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hD : 0 < |Cr| + 1 := by positivity
  set ε' : ℝ := c₁ / (|Cr| + 1) with hε'
  have hε0 : 0 < ε' := div_pos hc₁ hD
  refine ⟨UA ∩ (ball p₀ rT ×ˢ ball (0 : cylW2p Γ₀) ε'), hUAo.inter (isOpen_ball.prod isOpen_ball),
    ⟨hmA, mem_ball_self hrT, mem_ball_self hε0⟩, ?_⟩
  rintro ⟨p, x⟩ ⟨hqA, hp, hx⟩
  -- small elements of the span are mapped into `cylW1p`
  have hsmall : ∀ y : cylW2p Γ₀, (y : CylJet2 Γ₀) ∈
      Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) → y ∈ ball (0 : cylW2p Γ₀) ε' →
        graphDbarMap Φ (Jtilde H (J p)) Γ₀ (y : CylJet2 Γ₀) ∈ cylW1p Γ₀ := by
    intro y hy hyb
    refine hTS p hp _ hy ?_
    have hyn : ‖y‖ < ε' := by simpa using hyb
    have hlt : Cr * ‖y‖ < c₁ := by
      calc Cr * ‖y‖ ≤ |Cr| * ‖y‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ (|Cr| + 1) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (|Cr| + 1) * ε' := mul_lt_mul_of_pos_left hyn hD
        _ = c₁ := by rw [hε']; field_simp
    have hΩ : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
      measure_compl_null Γ₀
    filter_upwards [hUae y, hΩ] with z h hz
    have hb := hUs y z hz
    rw [h] at hb
    exact ⟨(norm_fst_le _).trans_lt (hb.trans_lt hlt), (norm_snd_le _).trans_lt (hb.trans_lt hlt)⟩
  -- continuity in the jet variable
  have hcont : ContinuousAt (fun y : cylW2p Γ₀ =>
      graphDbarMap Φ (Jtilde H (J p)) Γ₀ (y : CylJet2 Γ₀)) x := by
    have h1 := (hA.continuousOn.continuousAt (hUAo.mem_nhds hqA))
    exact h1.comp (f := fun y : cylW2p Γ₀ => ((p, y) : Λ × cylW2p Γ₀))
      (continuous_const.prodMk continuous_id).continuousAt
  -- density of the span in `cylW2p`
  set Sp : Set (cylW2p Γ₀) := {y | (y : CylJet2 Γ₀) ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)}
  have hcl : x ∈ closure Sp := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : (Subtype.val '' Sp : Set (CylJet2 Γ₀)) =
        (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) : Set (CylJet2 Γ₀)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, Submodule.le_topologicalClosure _ hz⟩, hz, rfl⟩
    show (x : CylJet2 Γ₀) ∈ closure (Subtype.val '' Sp)
    rw [himg, ← Submodule.topologicalClosure_coe]
    exact x.2
  haveI : (𝓝[Sp] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hev : ∀ᶠ y : cylW2p Γ₀ in 𝓝[Sp] x,
      graphDbarMap Φ (Jtilde H (J p)) Γ₀ ((y : cylW2p Γ₀) : CylJet2 Γ₀) ∈ cylW1p Γ₀ := by
    have hb : ball (0 : cylW2p Γ₀) ε' ∈ 𝓝[Sp] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hb] with y hy hyb
    exact hsmall y hy hyb
  have hclosed : IsClosed (cylW1p Γ₀ : Set (CylJet1 Γ₀)) := Submodule.isClosed_topologicalClosure _
  exact hclosed.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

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
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ U : Set (Λ × cylW2p Γ₀), IsOpen U ∧ ((p₀, 0) : Λ × cylW2p Γ₀) ∈ U ∧
      ∀ q ∈ U, graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀) ∈ cylW1p Γ₀ :=
  graphDbarMap_mem_cylW1p_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
