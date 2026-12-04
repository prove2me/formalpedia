-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.finrank_eq_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:23.588776+00:00
-- url     : https://prove2.me/submissions/f4aedcbd-d387-4b14-ac6a-a647ed7a729c

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge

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
theorem _root_.solution {LL M : Type} [Field LL] [AddCommGroup M] [Module LL M] (Φ : M ≃ₗ[LL] M)
    (S S' : Submodule LL M) (h : ∀ x, x ∈ S ↔ Φ x ∈ S') : finrank LL ↥S = finrank LL ↥S' := by
  have e : S.map (Φ : M →ₗ[LL] M) = S' := by
    ext y
    rw [Submodule.mem_map_equiv, h, Φ.apply_symm_apply]
  rw [← e, LinearEquiv.finrank_map_eq]
end GlobalTheory.Pst.BridgeInd
