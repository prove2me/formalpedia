-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.abPart_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:44.254438+00:00
-- url     : https://prove2.me/submissions/e9c607d9-d914-4797-a0b2-4c3e682bb81d

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_4e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusExtensionFiniteStatement
import Definitions.hex_69.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionAbelianQuotientStatement
import Definitions.hex_90.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAbPartTorusPos
import Definitions.hex_8b.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbelianPartExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_T_exists_torus_extension_finite
import Theorems.hex_0c.hex_ec.Thm_GlobalTheory_T_torus_extension_abelian_quotient
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_proved_CubePullSt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S)
    (L : Type) [Field L] [NumberField L] (z : Sp L ⟶ S) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L'), Nonempty (AbPart t (spMap e ≫ z)) := by
  obtain ⟨L', _, _, hfin, ⟨τ⟩⟩ := GlobalTheory.T.exists_torus_extension_finite S t.G t.semi L z
  have : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  have : NumberField L' := NumberField.of_module_finite L L'
  obtain ⟨PP', cub, sym, adj, prim, m, -⟩ := sabPull Out.proved_CubePullSt (spMap (algebraMap L L') ≫ z) t
  obtain ⟨tB, e, he, ha, hp⟩ := GlobalTheory.T.torus_extension_abelian_quotient E H L'
    ⟨(Over.pullback (spMap (algebraMap L L') ≫ z)).obj t.G, IsSemiAbelian.pullback _ t.G t.semi,
      OAct.pullback _ t.G t.act, PP', cub, sym, adj, prim⟩ τ
  exact ⟨L', _, inferInstance, algebraMap L L', ⟨⟨_, m, τ, tB, e, he, ha, hp⟩⟩⟩
