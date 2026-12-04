-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.map_eq_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:46:03.428521+00:00
-- url     : https://prove2.me/submissions/156c721e-b5cc-4eaf-b64b-a91f9e3a7595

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
theorem _root_.solution {S S' : IntermediateField ℚ_[l] (Om l)} {g : GQ l} (h : ∀ x, x ∈ S ↔ g x ∈ S') :
    S' = S.map (g : Om l →ₐ[ℚ_[l]] Om l) := by
  ext y
  rw [IntermediateField.mem_map]
  constructor
  · intro hy
    exact ⟨g⁻¹ y, (h _).2 (by rwa [show g (g⁻¹ y) = y from g.apply_symm_apply y]), g.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
end GlobalTheory.Pst.BridgeInd
