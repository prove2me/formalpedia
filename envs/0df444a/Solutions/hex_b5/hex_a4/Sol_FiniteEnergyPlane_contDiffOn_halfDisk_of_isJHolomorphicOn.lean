-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_halfDisk_of_isJHolomorphicOn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T11:06:22.194818+00:00
-- url     : https://prove2.me/submissions/3a9e4059-6474-455f-9ebb-68ebba4e8207
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_d2.hex_df.Thm_FiniteEnergyPlane_contDiffOn_two_halfDisk_of_isJHolomorphicOn
import Theorems.hex_49.hex_7c.Thm_FiniteEnergyPlane_isCompl_prod_map_tangent
import Theorems.hex_9b.hex_ef.Thm_FiniteEnergyPlane_fderivWithin_halfDisk_one_mem_of_real
import Theorems.hex_8f.hex_3a.Thm_FiniteEnergyPlane_isJHolomorphicOn_tangent_fderivWithin_halfDisk
import Theorems.hex_6b.hex_e9.Thm_FiniteEnergyPlane_contDiffOn_succ_halfDisk_of_fderivWithin_one
import Theorems.hex_86.hex_2c.Thm_JHolomorphic_isAlmostComplexOn_tangent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex



namespace FiniteEnergyPlane

open scoped ContDiff

universe u

theorem contDiffOn_halfDisk_of_isJHolomorphicOn_glue {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    ContDiffOn ℝ 1 u D → JHolomorphic.IsJHolomorphicOn J D₀ u → Set.MapsTo u D O →
    (∀ z ∈ D, z.im = 0 → u z ∈ L) →
    (∀ z ∈ D, z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) →
    ContDiffOn ℝ ∞ u D := by
  intro D D₀ hu hhol hmaps hbdry hL
  have hUD : UniqueDiffOn ℝ {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
    have hset : {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} = Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
      ext z; simp [mem_ball_zero_iff]
    rw [hset]
    refine uniqueDiffOn_convex ((convex_ball _ _).inter ?_) ?_
    · exact convex_halfSpace_ge Complex.imLm.isLinear 0
    · refine ⟨Complex.I / 2, mem_interior_iff_mem_nhds.2 ?_⟩
      have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨?_, ?_⟩)
        (Set.inter_subset_inter_right _ fun z (hz : 0 < z.im) => le_of_lt hz)
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
      · show 0 < (Complex.I / 2).im; simp
  have key : ∀ n : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (O : Set F),
      JHolomorphic.IsAlmostComplexOn J O → ∀ (L : Submodule ℝ F) (u : ℂ → F),
      ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} →
      JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u →
      Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O →
      (∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) →
      (∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → IsCompl L (L.map (J (u z) : F →ₗ[ℝ] F))) →
      ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
    intro n
    induction n with
    | zero =>
      intro F _ _ _ J O hJ L u hu _ _ _ _
      simpa using hu
    | succ n ih =>
      intro F _ _ _ J O hJ L u hu hhol hmaps hbdry hL
      have hu2 := contDiffOn_two_halfDisk_of_isJHolomorphicOn J O hJ L u hu hhol hmaps hbdry hL
      have hun := ih F J O hJ L u hu hhol hmaps hbdry hL
      have hds1 : ContDiffOn ℝ 1
          (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
          {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
        (hu2.fderivWithin hUD (m := 1) (by norm_num)).clm_apply contDiffOn_const
      have hv1 := hu.prodMk hds1
      have hvhol := isJHolomorphicOn_tangent_fderivWithin_halfDisk J O hJ u hu2 hhol hmaps
      have hvmaps : Set.MapsTo
          (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1))
          {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} (O ×ˢ Set.univ) :=
        fun z hz => ⟨hmaps hz, trivial⟩
      have hvb : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 →
          (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1) ∈ L.prod L :=
        fun z hz h0 => ⟨hbdry z hz h0, fderivWithin_halfDisk_one_mem_of_real L
          L.closed_of_finiteDimensional u (hu.differentiableOn one_ne_zero) hbdry z hz h0⟩
      have hvL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 →
          IsCompl (L.prod L) ((L.prod L).map
            ((((J (u z)).comp (ContinuousLinearMap.fst ℝ F F)).prod
              ((J (u z)).comp (ContinuousLinearMap.snd ℝ F F) +
                (fderiv ℝ J (u z) (fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)).comp
                  (ContinuousLinearMap.fst ℝ F F)) : F × F →L[ℝ] F × F) : F × F →ₗ[ℝ] F × F)) :=
        fun z hz h0 => by
          have hinj : Function.Injective (J (u z)) := by
            intro a b hab
            have h2 := hJ.2.2 _ (hmaps ⟨hz, h0.ge⟩)
            have ha := congrArg (fun T : F →L[ℝ] F => T a) h2
            have hb := congrArg (fun T : F →L[ℝ] F => T b) h2
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.id_apply] at ha hb
            rw [hab] at ha
            rw [ha] at hb
            exact neg_inj.1 hb
          exact isCompl_prod_map_tangent (J (u z)) _ hinj L (hL z hz h0)
      have hv := ih (F × F) _ (O ×ˢ Set.univ) (JHolomorphic.isAlmostComplexOn_tangent J O hJ)
        (L.prod L) _ hv1 hvhol hvmaps hvb hvL
      have hds : ContDiffOn ℝ (n + 1)
          (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
          {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
        contDiff_snd.comp_contDiffOn hv
      exact_mod_cast contDiffOn_succ_halfDisk_of_fderivWithin_one J O hJ u (n + 1) hu hhol hmaps
        hun hds
  refine contDiffOn_infty.2 fun n => ?_
  have h := key n E J O hJ L u hu hhol hmaps (fun z hz h0 => hbdry z ⟨hz, h0.ge⟩ h0)
    (fun z hz h0 => hL z ⟨hz, h0.ge⟩ h0)
  exact h.of_le (by exact_mod_cast Nat.le_succ n)

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    ContDiffOn ℝ 1 u D → JHolomorphic.IsJHolomorphicOn J D₀ u → Set.MapsTo u D O →
    (∀ z ∈ D, z.im = 0 → u z ∈ L) →
    (∀ z ∈ D, z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) →
    ContDiffOn ℝ ∞ u D :=
  contDiffOn_halfDisk_of_isJHolomorphicOn_glue J O hJ L u
