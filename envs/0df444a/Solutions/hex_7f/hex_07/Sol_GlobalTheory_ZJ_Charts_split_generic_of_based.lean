-- Prove2me | solution 1 for GlobalTheory.ZJ.Charts.split_generic_of_based
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:44.450181+00:00
-- url     : https://prove2.me/submissions/a293ae0a-75fb-47dd-86b7-10fcb0b6fe71

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibreStatement
import Definitions.hex_a4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorusStatement
import Definitions.hex_19.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibreStatement
import Definitions.hex_3f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatiosStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedBasePointFreeGenericFibreStatement
import Definitions.hex_93.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitGenericOfBasedWeightedCharts
import Theorems.hex_99.hex_f8.Thm_GlobalTheory_T_exists_splitTorus_kernel_genericFibre
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_T_generic_invariants_generated_by_ratios
import Theorems.hex_68.hex_f0.Thm_GlobalTheory_T_geometricallyConnected_basePointFree_generic_fibre
import Theorems.hex_ef.hex_fd.Thm_GlobalTheory_T_isMonHom_generic_fibre_kernel_torus
import Theorems.hex_50.hex_20.Thm_GlobalTheory_T_torusStable_weights_genericFibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
namespace Charts
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → Charts.Split (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) c := by
  intro R _ _ _ G _ _ _ _ _ C d c Sg _ hD hS a j hB
  obtain ⟨i, hi⟩ := GlobalTheory.T.exists_splitTorus_kernel_genericFibre R G C d c Sg hD hS a j hB
  obtain ⟨hst, hinv, hwt⟩ := GlobalTheory.T.torusStable_weights_genericFibre R G C d c Sg hD hS a j hB i hi
  obtain ⟨hc, hb⟩ := GlobalTheory.T.geometricallyConnected_basePointFree_generic_fibre R G C d c Sg hD hS
  exact ⟨hc, i, GlobalTheory.T.isMonHom_generic_fibre_kernel_torus R G C d c Sg hD hS a j hB i hi, hst, hinv, hwt, hb,
    GlobalTheory.T.generic_invariants_generated_by_ratios R G C d c Sg hD hS a j hB i hi hst⟩
end Charts
end GlobalTheory.ZJ
