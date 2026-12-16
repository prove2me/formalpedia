-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoCInftyLocOn_jtilde_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T22:56:12.715847+00:00
-- url     : https://prove2.me/submissions/c9c52dd4-b4e6-4f05-8945-c286e4e3b7ba

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_b7.hex_f6.Thm_JHolomorphic_tendstoCInftyLocOn_of_contDiffOn_prod
import Theorems.hex_84.hex_19.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem tendstoCInftyLocOn_jtilde_of_tendsto_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hJ₀ : IsCompatibleXiStructure H (J p₀)) (p : ℕ → Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (J (p k))) (Jtilde H (J p₀))
      {y : V n | y ≠ 0} := by
  have hO : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hproj : ContDiffOn ℝ ∞ (proj H) {y : V n | y ≠ 0} :=
    (jtilde_isAlmostComplexOn H hH (J p₀) hJ₀).2.1
  have hJp₀ : ContDiff ℝ ∞ (J p₀) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiffOn ℝ ∞ (Jtilde H (J p₀)) {y : V n | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH (J p₀) hJp₀
  have hId : ContDiffOn ℝ ∞ (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n))) {y : V n | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH _ contDiff_const
  have hZ : ContDiffOn ℝ ∞ (Jtilde H (fun _ => (0 : V n →L[ℝ] V n))) {y : V n | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH _ contDiff_const
  have hsnd : MapsTo (fun q : Λ × V n => q.2) (univ ×ˢ {y : V n | y ≠ 0}) {y : V n | y ≠ 0} :=
    fun q hq => hq.2
  have hJq : ContDiffOn ℝ ∞ (fun q : Λ × V n => J q.1 (proj H q.2)) (univ ×ˢ {y : V n | y ≠ 0}) :=
    hsmooth.comp_contDiffOn (contDiffOn_fst.prodMk ((hproj.comp contDiffOn_snd hsnd)))
  have hJ0q : ContDiffOn ℝ ∞ (fun q : Λ × V n => J p₀ (proj H q.2)) (univ ×ˢ {y : V n | y ≠ 0}) :=
    hJp₀.comp_contDiffOn (hproj.comp contDiffOn_snd hsnd)
  have hG : ContDiffOn ℝ ∞ (fun q : Λ × V n =>
      Jtilde H (J p₀) q.2 + (J q.1 (proj H q.2) - J p₀ (proj H q.2)).comp
        (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) q.2 - Jtilde H (fun _ => 0) q.2))
      (univ ×ˢ {y : V n | y ≠ 0}) :=
    (hA.comp contDiffOn_snd hsnd).add ((hJq.sub hJ0q).clm_comp
      ((hId.comp contDiffOn_snd hsnd).sub (hZ.comp contDiffOn_snd hsnd)))
  have hG' : ContDiffOn ℝ ∞ (fun q : Λ × V n => Jtilde H (J q.1) q.2) (univ ×ˢ {y : V n | y ≠ 0}) := by
    refine hG.congr fun q _ => ?_
    have := jtilde_sub_jtilde_eq_comp H (J q.1) (J p₀) q.2
    rw [← this]
    abel
  exact JHolomorphic.tendstoCInftyLocOn_of_contDiffOn_prod (fun p => Jtilde H (J p)) _ hO hG' p p₀ hp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hJ₀ : IsCompatibleXiStructure H (J p₀)) (p : ℕ → Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (J (p k))) (Jtilde H (J p₀))
      {y : V n | y ≠ 0} :=
  tendstoCInftyLocOn_jtilde_of_tendsto_aux H hH J hsmooth p₀ hJ₀ p hp
