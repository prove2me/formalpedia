-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarMap_contDiffOn_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T23:28:54.841745+00:00
-- url     : https://prove2.me/submissions/3259a772-2a7b-4ceb-a316-aa9e17506ef9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_46.hex_6d.Thm_FiniteEnergyPlane_exists_continuousOn_rep_cylW2p
import Theorems.hex_f3.hex_6a.Thm_Nemytskii_exists_contDiffOn_lp_superposition_affine
import Theorems.hex_b5.hex_ae.Thm_FiniteEnergyPlane_graphDbarJet_add_right
import Theorems.hex_66.hex_f7.Thm_FiniteEnergyPlane_graphDbarJet_rescaled_bounds_puncturedDisk
import Theorems.hex_4a.hex_b4.Thm_FiniteEnergyPlane_graphDbarJet_zero_section_contDiffOn_puncturedDisk



/-!
# Kreg leaf A 49cd059b: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

namespace KRA

instance fd1 : FiniteDimensional ℝ (ℂ [×1]→L[ℝ] ℂ) :=
  LinearEquiv.finiteDimensional
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toLinearEquiv.symm

instance fd2 : FiniteDimensional ℝ (ℂ [×2]→L[ℝ] ℂ) :=
  LinearEquiv.finiteDimensional
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ).toLinearEquiv.symm

lemma coeFn_cylLpOrZero {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f g : ℂ → X}
    (hg : MemLp g 4 (cylDiskMeasure Γ₀)) (h : f =ᵐ[cylDiskMeasure Γ₀] g) :
    (cylLpOrZero Γ₀ f : ℂ → X) =ᵐ[cylDiskMeasure Γ₀] g := by
  have hf : MemLp f 4 (cylDiskMeasure Γ₀) := hg.ae_eq h.symm
  unfold cylLpOrZero
  rw [dif_pos hf]
  exact hf.coeFn_toLp.trans h

lemma measure_compl_null (Γ₀ : Finset ℂ) :
    cylDiskMeasure Γ₀ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))ᶜ = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (t := (Γ₀ : Set ℂ)) ?_ (Γ₀.finite_toSet.measure_zero _)
  rintro z ⟨h1, h2⟩
  by_contra hz
  exact h1 ⟨h2, hz⟩

/-- The pointwise jet of a weighted 2-jet. -/
noncomputable def jfun (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) (y : CylJet2 Γ₀) (z : ℂ) :
    ℂ × (ℂ [×1]→L[ℝ] ℂ) :=
  graphDbarJet Φ Jt Γ₀ z (y.1 z) ((cylWeight Γ₀ z)⁻¹ • y.2.1 z) (((cylWeight Γ₀ z)⁻¹) ^ 2 • y.2.2 z)

lemma graphDbarMap_eq_jfun (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (y : CylJet2 Γ₀) :
    graphDbarMap Φ Jt Γ₀ y =
      (cylLpOrZero Γ₀ fun z => (jfun Φ Jt Γ₀ y z).1, cylLpOrZero Γ₀ fun z => (jfun Φ Jt Γ₀ y z).2) :=
  rfl

lemma key (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) (x : CylJet2 Γ₀)
    (T : Lp (ℂ × (ℂ [×1]→L[ℝ] ℂ)) 4 (cylDiskMeasure Γ₀)) (B : ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))
    (hB : MemLp B 4 (cylDiskMeasure Γ₀))
    (hx : jfun Φ Jt Γ₀ x =ᵐ[cylDiskMeasure Γ₀] (⇑T + B))
    (h0 : jfun Φ Jt Γ₀ 0 =ᵐ[cylDiskMeasure Γ₀] B) :
    graphDbarMap Φ Jt Γ₀ x =
      (((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 (cylDiskMeasure Γ₀) T,
        (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 (cylDiskMeasure Γ₀) T) :
          CylJet1 Γ₀) + graphDbarMap Φ Jt Γ₀ 0 := by
  have hsum : MemLp (⇑T + B) 4 (cylDiskMeasure Γ₀) := (Lp.memLp T).add hB
  have hm1 := (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hsum
  have hm2 := (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hsum
  have hb1 := (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hB
  have hb2 := (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hB
  have ex1 : (fun z => (jfun Φ Jt Γ₀ x z).1) =ᵐ[cylDiskMeasure Γ₀]
      ((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) ∘ (⇑T + B)) :=
    hx.mono fun z hz => by simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', hz]
  have ex2 : (fun z => (jfun Φ Jt Γ₀ x z).2) =ᵐ[cylDiskMeasure Γ₀]
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) ∘ (⇑T + B)) :=
    hx.mono fun z hz => by simp only [Function.comp_apply, ContinuousLinearMap.coe_snd', hz]
  have e01 : (fun z => (jfun Φ Jt Γ₀ 0 z).1) =ᵐ[cylDiskMeasure Γ₀]
      ((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) ∘ B) :=
    h0.mono fun z hz => by simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', hz]
  have e02 : (fun z => (jfun Φ Jt Γ₀ 0 z).2) =ᵐ[cylDiskMeasure Γ₀]
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) ∘ B) :=
    h0.mono fun z hz => by simp only [Function.comp_apply, ContinuousLinearMap.coe_snd', hz]
  rw [graphDbarMap_eq_jfun, graphDbarMap_eq_jfun]
  refine Prod.ext ?_ ?_
  · refine Lp.ext ?_
    refine (coeFn_cylLpOrZero hm1 ex1).trans ?_
    refine EventuallyEq.symm ?_
    filter_upwards [Lp.coeFn_add ((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4
        (cylDiskMeasure Γ₀) T) (cylLpOrZero Γ₀ fun z => (jfun Φ Jt Γ₀ 0 z).1),
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) T,
      coeFn_cylLpOrZero hb1 e01] with z h1 h2 h3
    rw [Prod.fst_add, h1, Pi.add_apply, h2, h3]
    simp
  · refine Lp.ext ?_
    refine (coeFn_cylLpOrZero hm2 ex2).trans ?_
    refine EventuallyEq.symm ?_
    filter_upwards [Lp.coeFn_add ((ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4
        (cylDiskMeasure Γ₀) T) (cylLpOrZero Γ₀ fun z => (jfun Φ Jt Γ₀ 0 z).2),
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)) T,
      coeFn_cylLpOrZero hb2 e02] with z h1 h2 h3
    rw [Prod.snd_add, h1, Pi.add_apply, h2, h3]
    simp

end KRA

open KRA in
set_option maxHeartbeats 2000000 in
theorem graphDbarMap_contDiffOn_puncturedDisk_aux (H : V 1 → ℝ)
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
      ContDiffOn ℝ 1 (fun q : Λ × cylW2p Γ₀ =>
        graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀)) U := by
  have hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1 := hu₀.1
  obtain ⟨Ur, Cr, hUc, hUs, hUae⟩ := exists_continuousOn_rep_cylW2p Γ₀ hΓ
  obtain ⟨r₁, hr₁, c₁, hc₁, K, hcont, hsm, hbd⟩ :=
    graphDbarJet_rescaled_bounds_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀
      Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨r₂, hr₂, hmem, hED⟩ :=
    graphDbarJet_zero_section_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth
      p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hb1 : ball p₀ r ⊆ ball p₀ r₁ := ball_subset_ball (min_le_left _ _)
  have hb2 : ball p₀ r ⊆ ball p₀ r₂ := ball_subset_ball (min_le_right _ _)
  set Ω : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hΩdef
  have hΩ : IsOpen Ω := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  set C' : ℝ := |Cr| + 2 with hC'
  -- the `L⁴` part of the third jet component
  let κ : cylW2p Γ₀ →L[ℝ] CylLp Γ₀ (ℂ [×2]→L[ℝ] ℂ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (cylW2p Γ₀).subtypeL)
  have hUs' : ∀ x, ∀ z ∈ Ω, ‖Ur x z‖ ≤ C' * ‖x‖ := fun x z hz =>
    (hUs x z hz).trans (mul_le_mul_of_nonneg_right (by rw [hC']; linarith [le_abs_self Cr])
      (norm_nonneg _))
  have hUL : ∀ x, eLpNorm (Ur x) 4 (cylDiskMeasure Γ₀) ≤ ENNReal.ofReal (C' * ‖x‖) := by
    intro x
    have hx1 : ‖(x : CylJet2 Γ₀).1‖ ≤ ‖x‖ := norm_fst_le _
    have hx2 : ‖(x : CylJet2 Γ₀).2.1‖ ≤ ‖x‖ := (norm_fst_le _).trans (norm_snd_le _)
    rw [eLpNorm_congr_ae (hUae x)]
    calc eLpNorm (fun z => ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z)) 4 (cylDiskMeasure Γ₀)
        ≤ eLpNorm (fun z => ‖(x : CylJet2 Γ₀).1 z‖ + ‖(x : CylJet2 Γ₀).2.1 z‖) 4
            (cylDiskMeasure Γ₀) := by
          refine eLpNorm_mono_real fun z => ?_
          rw [Prod.norm_def]
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
      _ ≤ eLpNorm (fun z => ‖(x : CylJet2 Γ₀).1 z‖) 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun z => ‖(x : CylJet2 Γ₀).2.1 z‖) 4 (cylDiskMeasure Γ₀) :=
          eLpNorm_add_le (Lp.aestronglyMeasurable _).norm (Lp.aestronglyMeasurable _).norm
            (by norm_num)
      _ = ENNReal.ofReal ‖(x : CylJet2 Γ₀).1‖ + ENNReal.ofReal ‖(x : CylJet2 Γ₀).2.1‖ := by
          rw [eLpNorm_norm, eLpNorm_norm, ← Lp.enorm_def, ← Lp.enorm_def,
            ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
      _ = ENNReal.ofReal (‖(x : CylJet2 Γ₀).1‖ + ‖(x : CylJet2 Γ₀).2.1‖) :=
          (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal (C' * ‖x‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (2 : ℝ) ≤ C' := by rw [hC']; linarith [abs_nonneg Cr]
          nlinarith [norm_nonneg x]
  obtain ⟨ε, hε, T, hT, hTae⟩ := Nemytskii.exists_contDiffOn_lp_superposition_affine
    (cylDiskMeasure Γ₀) Ω hΩ (measure_compl_null Γ₀) Ur C' hUc hUs' hUL κ
    (fun p z a Q => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z a.1 ((cylWeight Γ₀ z)⁻¹ • a.2)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • Q)) p₀ r c₁ K hr0 hc₁
    (fun p hp => hcont p (hb1 hp))
    (fun z hz => (hsm z hz).mono (prod_mono hb1 subset_rfl))
    (fun p _ z _ a _ Q Q' => by
      have := graphDbarJet_add_right Φ (Jtilde H (J p)) Γ₀ z a.1 ((cylWeight Γ₀ z)⁻¹ • a.2)
        (((cylWeight Γ₀ z)⁻¹) ^ 2 • Q) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Q')
      convert this using 2
      · congr 1
        exact smul_add _ _ _
      · congr 1
        ext
        simp)
    (fun k hk z hz p hp a ha Q => hbd k hk z hz p (hb1 hp) a ha Q)
  refine ⟨ball p₀ r ×ˢ ball (0 : cylW2p Γ₀) ε, isOpen_ball.prod isOpen_ball,
    ⟨mem_ball_self hr0, mem_ball_self hε⟩, ?_⟩
  have hG : ContDiffOn ℝ 1 (fun q : Λ × cylW2p Γ₀ =>
      ((((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 (cylDiskMeasure Γ₀) (T q),
        (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 (cylDiskMeasure Γ₀) (T q)) :
          CylJet1 Γ₀) + graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ 0))
      (ball p₀ r ×ˢ ball (0 : cylW2p Γ₀) ε) := by
    refine ContDiffOn.add ?_ ?_
    · exact (((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4
        (cylDiskMeasure Γ₀)).contDiff.comp_contDiffOn hT).prodMk
        ((((ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4
        (cylDiskMeasure Γ₀)).contDiff.comp_contDiffOn hT))
    · exact (hED.mono hb2).comp contDiffOn_fst (fun q hq => hq.1)
  refine hG.congr fun q hq => ?_
  have hp2 : q.1 ∈ ball p₀ r₂ := hb2 hq.1
  have hF0 : ∀ z, graphDbarJet Φ (Jtilde H (J q.1)) Γ₀ z (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)).1
      ((cylWeight Γ₀ z)⁻¹ • (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)).2)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : ℂ [×2]→L[ℝ] ℂ)) =
        graphDbarJet Φ (Jtilde H (J q.1)) Γ₀ z 0 0 0 := by
    intro z
    congr 1
    · ext; simp
    · ext; simp
  have hx : jfun Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀) =ᵐ[cylDiskMeasure Γ₀]
      (⇑(T q) + fun z => graphDbarJet Φ (Jtilde H (J q.1)) Γ₀ z 0 0 0) := by
    filter_upwards [hTae q hq, hUae q.2] with z h1 h2
    rw [Pi.add_apply, h1]
    beta_reduce
    rw [hF0 z, sub_add_cancel, h2]
    rfl
  have hz1 : ⇑((0 : CylJet2 Γ₀).1) =ᵐ[cylDiskMeasure Γ₀] 0 := Lp.coeFn_zero _ _ _
  have hz2 : ⇑((0 : CylJet2 Γ₀).2.1) =ᵐ[cylDiskMeasure Γ₀] 0 := Lp.coeFn_zero _ _ _
  have hz3 : ⇑((0 : CylJet2 Γ₀).2.2) =ᵐ[cylDiskMeasure Γ₀] 0 := Lp.coeFn_zero _ _ _
  have h0 : jfun Φ (Jtilde H (J q.1)) Γ₀ 0 =ᵐ[cylDiskMeasure Γ₀]
      fun z => graphDbarJet Φ (Jtilde H (J q.1)) Γ₀ z 0 0 0 := by
    filter_upwards [hz1, hz2, hz3] with z h1 h2 h3
    unfold jfun
    rw [h1, h2, h3]
    exact hF0 z
  exact key Φ _ Γ₀ _ (T q) _ (hmem q.1 hp2) hx h0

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
      ContDiffOn ℝ 1 (fun q : Λ × cylW2p Γ₀ =>
        graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀)) U :=
  graphDbarMap_contDiffOn_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
