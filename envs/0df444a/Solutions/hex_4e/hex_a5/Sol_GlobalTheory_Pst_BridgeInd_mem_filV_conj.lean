-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.mem_filV_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:17.744703+00:00
-- url     : https://prove2.me/submissions/d9229b33-31a4-47f0-b047-34966ece18ad

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_Pst_BridgeInd_filV_eq
import Theorems.hex_85.hex_85.Thm_GlobalTheory_Pst_BridgeInd_conjdR_mem_filV
import Theorems.hex_e4.hex_49.Thm_GlobalTheory_Pst_BridgeInd_conjdR_inv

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
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution (K K' : FinExt l) (σ : GQ l) (a : ℤ) (x : V ⊗[ℚ_[l]] P.R.BdR) :
    x ∈ FilV (P.PD K) (LL := LL) (V := V) a ↔ conjdR P LL V σ x ∈ FilV (P.PD K') (LL := LL) (V := V) a := by
  rw [← filV_eq P K K' a]
  refine ⟨conjdR_mem_filV P K σ a, fun h => ?_⟩
  rw [← conjdR_inv P (LL := LL) σ x]
  exact conjdR_mem_filV P K σ⁻¹ a h
end GlobalTheory.Pst.BridgeInd
