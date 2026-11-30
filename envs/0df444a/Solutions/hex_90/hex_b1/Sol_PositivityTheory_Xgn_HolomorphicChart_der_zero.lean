-- Prove2me | solution 1 for PositivityTheory.Xgn.HolomorphicChart.der_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:52:08.623169+00:00
-- url     : https://prove2.me/submissions/d848cec9-8fdd-4e1e-ac7b-ea0e2e094793

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.HolomorphicChart
theorem _root_.solution {K A : Type} [Field K] [CommRing A] [Algebra K A] {d : ℕ} (z : Fin d → A)
    (hsp : Submodule.span A (Set.range fun i => KaehlerDifferential.D K A (z i)) = ⊤)
    (ψ : A →+* ℂ) (δ : A →+ ℂ) (hmul : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a)
    (hK : ∀ k, δ (algebraMap K A k) = 0) (hz : ∀ i, δ (z i) = 0) (a : A) : δ a = 0 := by
  let : Algebra A ℂ := ψ.toAlgebra
  let : Algebra K ℂ := (ψ.comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L : A →ₗ[K] ℂ :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun k a => by
        rw [Algebra.smul_def, hmul, hK, mul_zero, add_zero]; rfl }
  let D : Derivation K A ℂ := Derivation.mk' L fun a b => hmul a b
  have h0 : D.liftKaehlerDifferential = 0 := by
    apply LinearMap.ext_on_range hsp
    intro i
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact hz i
  have := D.liftKaehlerDifferential_comp_D a
  rw [h0] at this
  exact this.symm
end PositivityTheory.Xgn.HolomorphicChart
