-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.finrank_eq_of_mem_iff_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:10.010915+00:00
-- url     : https://prove2.me/submissions/ee03b2ff-2f96-4f71-ab0a-cb46907f48fe

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_ae.hex_60.Thm_GlobalTheory_Pst_BridgeInd_map_eq_of_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution {S S' : IntermediateField ℚ_[l] (Om l)} {g : GQ l}
    (h : ∀ x, x ∈ S ↔ g x ∈ S') : finrank ℚ_[l] ↥S = finrank ℚ_[l] ↥S' := by
  rw [map_eq_of_mem_iff h]
  exact (IntermediateField.equivMap S _).toLinearEquiv.finrank_eq
end GlobalTheory.Pst.BridgeInd
