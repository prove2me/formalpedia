-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.mem_GK_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:39.950392+00:00
-- url     : https://prove2.me/submissions/9cf0ae4d-00a3-4df8-81bf-a250c52fdc25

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
theorem _root_.solution {K K' : FinExt l} {g : GQ l} (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1) {h : GQ l}
    (hh : h ∈ GK K) : g * h * g⁻¹ ∈ GK K' := by
  rw [GK, IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro y hy
  have hy' : g⁻¹ y ∈ K.1 := (hK _).2 (by rwa [show g (g⁻¹ y) = y from g.apply_symm_apply y])
  show g (h (g⁻¹ y)) = y
  rw [hh _ hy']
  exact g.apply_symm_apply y
end GlobalTheory.Pst.BridgeInd
