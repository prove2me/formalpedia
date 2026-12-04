-- Prove2me | solution 1 for GlobalTheory.OrientedCoord.coord_symm_ratW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:26:36.789993+00:00
-- url     : https://prove2.me/submissions/751b7e74-1964-4edd-92d9-8ad0d94da749

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
import Theorems.hex_61.hex_58.Thm_GlobalTheory_OrientedCoord_coord_symm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.Mem.Th GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrientedCoord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.OrientedCoord
theorem _root_.solution (S T : HSp D) (γ : Matrix (Fin S.rank) (Fin T.rank) D.host.E) :
    (coord S T).symm (ratW S T γ) = ratW T S (γᵀ * S.gram) := by
  rw [coord_symm_apply]
  unfold ratW
  rw [Matrix.map_mul, Matrix.transpose_map]
end GlobalTheory.OrientedCoord
