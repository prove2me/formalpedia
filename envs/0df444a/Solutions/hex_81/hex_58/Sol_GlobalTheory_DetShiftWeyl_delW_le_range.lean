-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.delW_le_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:10.653036+00:00
-- url     : https://prove2.me/submissions/0e0db203-88aa-4676-bce3-825696c47837

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ) :
    DelW p T N ν ≤ (polFunAdd ℂ_[p] T N).range := by
  unfold DelW
  rw [AddSubgroup.closure_le]
  rintro F ⟨r, f, -, -, rfl⟩
  refine ⟨C r * ∏ τ, rename (fun k : Fin N × Fin N => (τ, k.1, k.2))
    (MvPolynomial.map (Int.castRingHom ℂ_[p]) (f τ)), ?_⟩
  funext y
  simp [polFunAdd, polFun, eval_rename, Function.comp_def]
end GlobalTheory.DetShiftWeyl
