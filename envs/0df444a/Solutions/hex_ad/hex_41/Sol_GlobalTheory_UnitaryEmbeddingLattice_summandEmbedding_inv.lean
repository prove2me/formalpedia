-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingLattice.summandEmbedding_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:09.332496+00:00
-- url     : https://prove2.me/submissions/de11be30-9dfb-4346-884f-9459895338df

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_mul
import Theorems.hex_99.hex_98.Thm_GlobalTheory_WeierstrassFormal_map_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)
namespace GlobalTheory.UnitaryEmbeddingLattice
theorem _root_.solution (d : HermitianOrthogonalExtensionData Y V 1 1) (h : GA D Y) : stabilizerEmbedding d h⁻¹ = (stabilizerEmbedding d h)⁻¹ :=
  map_inv (MonoidHom.mk' (stabilizerEmbedding d) (GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_mul d)) h
end GlobalTheory.UnitaryEmbeddingLattice
