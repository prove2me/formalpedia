-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.multV_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:15:45.498253+00:00
-- url     : https://prove2.me/submissions/a8f27391-127b-45c1-a56b-1f5bd3507e2a

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_ba.hex_62.Thm_GlobalTheory_Pst_BridgeInd_finrank_eq_of_mem_iff
import Theorems.hex_35.hex_4e.Thm_GlobalTheory_Pst_BridgeInd_mem_FildR_conj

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
variable {K K' : FinExt l} {g : GQ l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K') V}
  (hρ : ∀ (h : ↥(GK K)) (h' : ↥(GK K')), (h' : GQ l) = g * h * g⁻¹ → ρ' h' = ρ h)
  (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1)
include hρ hK
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution (τ₁ : ↥K.1 →ₐ[ℚ_[l]] LL) (τ₂ : ↥K'.1 →ₐ[ℚ_[l]] LL)
    (hτ : ∀ (c : ↥K.1) (c' : ↥K'.1), (c' : Om l) = g c → τ₂ c' = τ₁ c) (a : ℤ) :
    multV (P.PD K) ρ τ₁ a = multV (P.PD K') ρ' τ₂ a := by
  unfold multV
  rw [finrank_eq_of_mem_iff _ _ _ (mem_FildR_conj P hρ hK τ₁ τ₂ hτ a),
    finrank_eq_of_mem_iff _ _ _ (mem_FildR_conj P hρ hK τ₁ τ₂ hτ (a + 1))]
end GlobalTheory.Pst.BridgeInd
