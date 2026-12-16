-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:33:20.646801+00:00
-- url     : https://prove2.me/submissions/8f7fd2c5-386d-4a01-846b-f72e5679c7e7

import Mathlib
import Theorems.hex_ab.hex_86.Thm_Chemotaxis_Paper1_wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosEquilibriumDescent_zero
    (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p C 0 = C := by
  simp [wholeLineCauchyChiPosEquilibriumDescent]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem solution
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  let ue : ℝ → ℝ → ℝ := fun t x =>
    (wholeLineBUCTrajectoryExtend hT.le U t).1 x
  have hjoint : Continuous (fun q : ℝ × ℝ => ue q.1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases ht0 : t = 0
  · subst t
    have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hext0 : wholeLineBUCTrajectoryExtend hT.le U 0 = U ⟨0, hzero⟩ :=
      wholeLineBUCTrajectoryExtend_eq hT.le U hzero
    have hU0 : U ⟨0, hzero⟩ = u₀ := by
      simpa [U] using wholeLineCauchyBUCMildFixedPoint_initial
        p hM hT.le u₀ hsmall hzero
    change (wholeLineBUCTrajectoryExtend hT.le U 0).1 x ≤
      wholeLineCauchyChiPosEquilibriumDescent p C 0
    rw [hext0, hU0, wholeLineCauchyChiPosEquilibriumDescent_zero]
    exact hinit x
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let S : ℝ := (t + T) / 2
  have hSpos : 0 < S := by
    dsimp [S]
    linarith
  have hST : S < T := by
    dsimp [S]
    linarith [ht.2]
  have htS : t ≤ S := by
    dsimp [S]
    linarith [ht.2]
  have hclosedStrip : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ y,
      ue s y ∈ Set.Icc (0 : ℝ) M := by
    intro s hs y
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hST.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U s = U ⟨s, hsT⟩ :=
      wholeLineBUCTrajectoryExtend_eq hT.le U hsT
    simpa [ue, hext, U] using hstrip ⟨s, hsT⟩ y
  have hbarrier :=
    wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde
      p hχ_pos hsuper hSpos hC hjoint
      (fun s hs y => (hclosedStrip s hs y).1)
      (fun s hs y => (hclosedStrip s hs y).2)
      (by
        intro y
        have hzeroT : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
        have hext0 : wholeLineBUCTrajectoryExtend hT.le U 0 = U ⟨0, hzeroT⟩ :=
          wholeLineBUCTrajectoryExtend_eq hT.le U hzeroT
        have hU0 : U ⟨0, hzeroT⟩ = u₀ := by
          simpa [U] using wholeLineCauchyBUCMildFixedPoint_initial
            p hM hT.le u₀ hsmall hzeroT
        simpa [ue, hext0, hU0] using hinit y)
      (by
        intro s y hs
        have hsT : s < T := hs.2.trans_lt hST
        simpa [ue, U] using
          (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
            p (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
            hM hT.le u₀ hsmall hs.1 hsT
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) hstrip y).differentiableAt.hasDerivAt)
      (by
        intro s y hs
        have hsT : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨hs.1.le, hs.2.trans hST.le⟩
        let zs : Set.Icc (0 : ℝ) T := ⟨s, hsT⟩
        have hext : wholeLineBUCTrajectoryExtend hT.le U s = U zs :=
          wholeLineBUCTrajectoryExtend_eq hT.le U hsT
        change HasDerivAt (fun q : ℝ =>
          (wholeLineBUCTrajectoryExtend hT.le U s).1 q)
          (deriv (fun q : ℝ =>
            (wholeLineBUCTrajectoryExtend hT.le U s).1 q) y) y
        rw [hext]
        simpa [U, zs] using
          (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
            p hM hT.le u₀ hsmall zs hs.1 y).differentiableAt.hasDerivAt)
      (by
        intro s y hs
        have hsT : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨hs.1.le, hs.2.trans hST.le⟩
        let zs : Set.Icc (0 : ℝ) T := ⟨s, hsT⟩
        have hext : wholeLineBUCTrajectoryExtend hT.le U s = U zs :=
          wholeLineBUCTrajectoryExtend_eq hT.le U hsT
        have hwindow : ∀ r ∈ Set.Icc (s / 2) s, ∀ q,
            (wholeLineBUCTrajectoryExtend hT.le
              (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) r).1 q ∈
                Set.Icc (0 : ℝ) M := by
          intro r _hr q
          exact hstrip (Set.projIcc 0 T hT.le r) q
        change HasDerivAt
          (fun q : ℝ => deriv (fun r : ℝ =>
            (wholeLineBUCTrajectoryExtend hT.le U s).1 r) q)
          (deriv (fun q : ℝ => deriv (fun r : ℝ =>
            (wholeLineBUCTrajectoryExtend hT.le U s).1 r) q) y) y
        rw [hext]
        simpa [U, zs] using
          (wholeLineCauchyBUCMildFixedPoint_spatial_second_hasDerivAt_positive
            (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
            p hM hT.le u₀ hsmall zs hs.1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) hwindow y).differentiableAt.hasDerivAt)
      (by
        intro s y hs
        have hsTlt : s < T := hs.2.trans_lt hST
        have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hsTlt.le⟩
        let zs : Set.Icc (0 : ℝ) T := ⟨s, hsT⟩
        have hext : wholeLineBUCTrajectoryExtend hT.le U s = U zs :=
          wholeLineBUCTrajectoryExtend_eq hT.le U hsT
        have htime :=
          (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
            p (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
            hM hT.le u₀ hsmall hs.1 hsTlt
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) hstrip y).deriv
        have hux :=
          (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
            p hM hT.le u₀ hsmall zs hs.1 y).differentiableAt.hasDerivAt
        have hflux := (wholeLineChemotaxisFlux_hasDerivAt p
          (WholeLineBUC.isCUnifBdd (U zs))
          (fun q => (hstrip zs q).1) hux).deriv
        rw [hflux] at htime
        simpa [ue, U, hext, wholeLineLogisticSource, reactionFun] using htime)
  simpa [ue, U] using hbarrier t ⟨htpos.le, htS⟩ x
