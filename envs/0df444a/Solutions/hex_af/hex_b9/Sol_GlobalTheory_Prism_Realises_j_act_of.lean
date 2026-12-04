-- Prove2me | solution 1 for GlobalTheory.Prism.Realises.j_act_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:15.704699+00:00
-- url     : https://prove2.me/submissions/ca34c4f5-9e0f-4409-abae-bcb40ea67428

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_0e.hex_be.Thm_GlobalTheory_Prism_IsAinf_eq_galHom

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
open GlobalTheory.Prism.Realises
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
  {T : Type} [AddCommGroup T] [Module ℤ_[l] T] {ρ ρ' : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
  {j : E.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T)}
namespace GlobalTheory.Prism.Realises
theorem _root_.solution (H : Realises K E P e T ρ j) (g : ↥(GK K)) (h : Hom P P)
    (hh : ∀ a, e (h.f a) = Per.σA (g : GQ l) (e a)) (x : E.M P) :
    j (E.tr h x) = TensorProduct.map (galW l (g : GQ l)).toLinearMap (ρ g) (j x) := by
  obtain rfl := H.ainf.eq_galHom g h hh
  exact H.j_act g x
end GlobalTheory.Prism.Realises
