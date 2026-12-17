-- Prove2me | solution 1 for SheetDecomposition.sheet_pieces_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:46:43.5093+00:00
-- url     : https://prove2.me/submissions/d6a9eaba-fbe0-4e66-b4a1-d1bbd637b5b0

import Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Definitions.hex_0c.hex_de.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeets
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_77.hex_9a.Def_Development_WeilBound_CoreStatements_VolumeEquality_SheetPiecesExistence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_54.hex_be.Thm_SheetDecomposition_baseUnifEx
import Theorems.hex_14.hex_15.Thm_SheetDecomposition_chartMeets
import Theorems.hex_1a.hex_01.Thm_SheetDecomposition_coverRoots
import Theorems.hex_09.hex_7d.Thm_SheetDecomposition_holNull
import Theorems.hex_b0.hex_b7.Thm_SheetDecomposition_locInj
import Theorems.hex_35.hex_db.Thm_SheetDecomposition_pieces_of
import Theorems.hex_bb.hex_55.Thm_SheetDecomposition_rootBranches


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
namespace SheetDecomposition
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd), Nonempty (Pieces Or) := by
  intro hG E _ _ _ _ H D Xo l c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or
  exact SheetDecomposition.pieces_of Or SheetDecomposition.holNull SheetDecomposition.chartMeets SheetDecomposition.rootBranches SheetDecomposition.coverRoots SheetDecomposition.locInj SheetDecomposition.baseUnifEx hG
end SheetDecomposition
