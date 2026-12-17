-- Prove2me | solution 1 for GlobalTheory.LieFilt.LocRegPf.minor_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:42:38.167029+00:00
-- url     : https://prove2.me/submissions/fd4be671-ea0b-4dee-a1e4-c1a4b09cdfcf

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedMinorNormsStatement
import Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizingStatement
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocalStatement
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityCriterionNormalModel
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_a7.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodReductionPointAffineOpenStatement
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveGenericFibreSectionRestrictionStatement
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetAnalytic
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.LocRegPf
variable {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
namespace GlobalTheory.LieFilt.LocRegPf
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : κ ≃ Fin g) (k : ℕ)
    (P : Matrix (Fin g) κ R) : minor bl w k (P.map f) = f (minor bl w k P) := by
  unfold minor
  rw [RingHom.map_det]
  rfl
end GlobalTheory.LieFilt.LocRegPf
