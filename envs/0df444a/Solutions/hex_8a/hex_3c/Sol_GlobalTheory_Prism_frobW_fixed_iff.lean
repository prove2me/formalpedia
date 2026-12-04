-- Prove2me | solution 1 for GlobalTheory.Prism.frobW_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:56:19.977565+00:00
-- url     : https://prove2.me/submissions/b4aefa2e-16c0-4e0f-ac96-d0ea320ddd62

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.Prism
theorem _root_.solution (a : WCb l) : frobW l a = a ↔ ∃ z : ℤ_[l], a = algebraMap ℤ_[l] (WCb l) z := by
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ => hz ▸ (frobW l).commutes z⟩
  have h1 : ∀ n, ∃ c : ZMod l, ZMod.castHom (dvd_refl l) (Cb l) c = a.coeff n := fun n => by
    have h2 : a.coeff n ^ l = a.coeff n := congrArg (fun w : WCb l => w.coeff n) h
    have h3 := (Subfield.mem_bot_iff_pow_eq_self (Cb l) l).2 h2
    rw [← ZMod.fieldRange_castHom_eq_bot l] at h3
    exact h3
  choose c hc using h1
  refine ⟨WittVector.equiv l (WittVector.mk l c), WittVector.ext fun n => ?_⟩
  change _ = ZMod.castHom (dvd_refl l) (Cb l)
    (((WittVector.equiv l).symm (WittVector.equiv l (WittVector.mk l c))).coeff n)
  rw [RingEquiv.symm_apply_apply, ← hc]
  rfl
end GlobalTheory.Prism
