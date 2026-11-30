-- Prove2me | solution 1 for GlobalTheory.RegSS.Laurent.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:07:39.796297+00:00
-- url     : https://prove2.me/submissions/c9c6a091-dbce-4a04-8c52-117ad71bf128

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPoints
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_RegSS_Laurent_ev_single
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.Laurent
variable {F : Type} [Field F] {s : ℕ}
namespace GlobalTheory.RegSS.Laurent
theorem _root_.solution {E : Type} [CommRing E] [Algebra F E]
    (x : E ⊗[F] AddMonoidAlgebra F (Fin s → ℤ)) :
    ∃ c : (Fin s → ℤ) →₀ E ⊗[F] F, ∀ t : Fin s → Fˣ,
      Algebra.TensorProduct.map (AlgHom.id F E) (ev t) x =
        c.sum fun a y => ((∏ j, t j ^ a j : Fˣ) : F) • y := by
  have hadd : ∀ x y : E ⊗[F] AddMonoidAlgebra F (Fin s → ℤ),
      (∃ c : (Fin s → ℤ) →₀ E ⊗[F] F, ∀ t : Fin s → Fˣ,
        Algebra.TensorProduct.map (AlgHom.id F E) (ev t) x =
          c.sum fun a y => ((∏ j, t j ^ a j : Fˣ) : F) • y) →
      (∃ c : (Fin s → ℤ) →₀ E ⊗[F] F, ∀ t : Fin s → Fˣ,
        Algebra.TensorProduct.map (AlgHom.id F E) (ev t) y =
          c.sum fun a y => ((∏ j, t j ^ a j : Fˣ) : F) • y) →
      (∃ c : (Fin s → ℤ) →₀ E ⊗[F] F, ∀ t : Fin s → Fˣ,
        Algebra.TensorProduct.map (AlgHom.id F E) (ev t) (x + y) =
          c.sum fun a y => ((∏ j, t j ^ a j : Fˣ) : F) • y) := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, fun t => ?_⟩
    rw [map_add, hc, hd, Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
  induction x with
  | zero => exact ⟨0, fun t => by simp⟩
  | add x y hx hy => exact hadd x y hx hy
  | tmul e p =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun t => by simp⟩
    | add p q hp hq => rw [TensorProduct.tmul_add]; exact hadd _ _ hp hq
    | single a c =>
      refine ⟨Finsupp.single a (e ⊗ₜ c), fun t => ?_⟩
      rw [Finsupp.sum_single_index (by simp), Algebra.TensorProduct.map_tmul, ev_single,
        AlgHom.id_apply, mul_comm, ← smul_eq_mul, TensorProduct.tmul_smul]
end GlobalTheory.RegSS.Laurent
