-- Prove2me | solution 1 for GlobalTheory.FlagEmb.DR.pt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:23.627398+00:00
-- url     : https://prove2.me/submissions/5afdc6c0-3977-4daa-8b76-833f6a96c43d

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralFlagCellOfValuedFieldStatement
import Definitions.hex_80.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRingStatement
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEmbeddingProjectiveStatement
import Definitions.hex_c6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbeddingStatement
import Definitions.hex_ef.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenActionStatement
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_05.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChainStatement
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoverNormalProjectiveChartsStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
import Definitions.hex_70.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartTransitionStatement
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrameStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartSectionStatement
import Definitions.hex_3b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValuesStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_c2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExists
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.DR
namespace GlobalTheory.FlagEmb.DR
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] {N : ℕ} {c c' : R →+* A} {v v' : Fin (N + 1) → A} {h h'}
    (e : c = c') (e' : v = v') : pt c v h = pt c' v' h' := by
  subst e e'
  rfl
end GlobalTheory.FlagEmb.DR
