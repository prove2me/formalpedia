-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.fil_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:07:48.834884+00:00
-- url     : https://prove2.me/submissions/77b23415-29f1-40ec-937b-1902b15657fc

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_Pst_BridgeInd_mem_GK_bot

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
theorem _root_.solution (K : FinExt l) (σ : GQ l) (a : ℤ) {b : P.R.BdR} (hb : b ∈ (P.PD K).Fil a) :
    P.actQdR σ b ∈ (P.PD K).Fil a := by
  have e := P.PD_Fil K (botExt l) a
  rw [← SetLike.mem_coe, e] at hb ⊢
  have := (P.PD (botExt l)).Fil_G ⟨σ, mem_GK_bot σ⟩ a b hb
  rwa [P.PD_actdR] at this
end GlobalTheory.Pst.BridgeInd
