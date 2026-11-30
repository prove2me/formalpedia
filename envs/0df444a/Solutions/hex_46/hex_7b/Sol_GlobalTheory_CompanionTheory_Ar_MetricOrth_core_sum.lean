-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.MetricOrth.core_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:06.776629+00:00
-- url     : https://prove2.me/submissions/73319aa9-2ad7-4271-bcc4-999dc8398206

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_9f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieMetricStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_80.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsOrthogonalLieMetric
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.MetricOrth
namespace GlobalTheory.CompanionTheory.Ar.MetricOrth
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {T : Type} [Fintype T] (core : InnerProductSpace.Core ℂ V)
    (P : T → V →ₗ[ℂ] V) (hP : ∑ τ, P τ = 1) :
    ∃ core' : InnerProductSpace.Core ℂ V, ∀ x y, core'.inner x y = ∑ τ, core.inner (P τ x) (P τ y) := by
  refine ⟨{ inner := fun x y => ∑ τ, core.inner (P τ x) (P τ y)
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_ }, fun _ _ => rfl⟩
  · intro x y
    simp only [map_sum]
    exact Finset.sum_congr rfl fun τ _ => core.conj_inner_symm _ _
  · intro x
    simp only [map_sum]
    exact Finset.sum_nonneg fun τ _ => core.re_inner_nonneg _
  · intro x y z
    simp only [map_add, core.add_left, Finset.sum_add_distrib]
  · intro x y r
    simp only [map_smul, core.smul_left, Finset.mul_sum]
  · intro x hx
    have h1 : ∑ τ, RCLike.re (core.inner (P τ x) (P τ x)) = 0 := by
      have := congrArg RCLike.re hx
      simpa only [map_sum, map_zero] using this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => core.re_inner_nonneg (P τ x)).1 h1
    have h3 : ∀ τ, P τ x = 0 := by
      intro τ
      apply core.definite
      have hc := core.conj_inner_symm (P τ x) (P τ x)
      apply Complex.ext
      · simpa using h2 τ (Finset.mem_univ _)
      · have := congrArg Complex.im hc
        simp at this
        simp
        linarith
    have : x = ∑ τ, P τ x := by
      have := congrArg (fun f : V →ₗ[ℂ] V => f x) hP
      simpa [LinearMap.sum_apply] using this.symm
    rw [this]
    exact Finset.sum_eq_zero fun τ _ => h3 τ
end GlobalTheory.CompanionTheory.Ar.MetricOrth
