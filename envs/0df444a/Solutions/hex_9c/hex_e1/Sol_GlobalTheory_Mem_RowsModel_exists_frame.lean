-- Prove2me | solution 1 for GlobalTheory.Mem.RowsModel.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:57:23.885587+00:00
-- url     : https://prove2.me/submissions/16910741-3b92-4a59-bee2-8f35e9bbbbbd

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.RowsModel
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : InnerProductSpace.Core ℂ V) :
    ∃ e : Euc (Module.finrank ℂ V) ≃ₗ[ℂ] V, ∀ x y, inner ℂ x y = c.inner (e x) (e y) := by
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  refine ⟨(stdOrthonormalBasis ℂ V).repr.symm.toLinearEquiv, fun x y => ?_⟩
  exact ((stdOrthonormalBasis ℂ V).repr.symm.inner_map_map x y).symm
end GlobalTheory.Mem.RowsModel
