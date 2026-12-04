-- Prove2me | solution 1 for GlobalTheory.GKFactor.UnitaryInt.cell_mul_simpleU_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:11:48.281915+00:00
-- url     : https://prove2.me/submissions/6014ca3d-8468-47de-ba8f-3b9b0fc7b9fe

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMulSimpleUIntegral
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_GKFactor_UnitaryInt_cell_conj_mul_integral
import Theorems.hex_8e.hex_d6.Thm_GlobalTheory_GKFactor_UnitaryInt_simpleU_hyps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKFactor GlobalTheory.GKFactor.UnitaryInt
open GlobalTheory.GKFactor
variable {L : Type} [Field L] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
namespace GlobalTheory.GKFactor.UnitaryInt
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ)
    (w' : Equiv.Perm (Fin n)) (k : Fin (n / 2)),
    (∀ i : Fin n, w' i.rev = (w' i).rev) → w' (lo k) < w' (partnerU k) → ∀ (x' y : GL (Fin n) L),
    x' ∈ GLint (Fin n) (intL L) → IsWeylRep w' x' → IsWeylRep (simpleU k) y →
    ∀ u₁ ∈ cell x', ∀ u₂ ∈ cell y, x' * u₂ * x'⁻¹ * u₁ ∈ GLint (Fin n) (intL L) →
      u₁ ∈ GLint (Fin n) (intL L) ∧ u₂ ∈ GLint (Fin n) (intL L) := by
  intro L _ _ n w' k hw hlt x' y hxO hx hy u₁ hu₁ u₂ hu₂ hg
  obtain ⟨H1, H2⟩ := simpleU_hyps k w' hw hlt
  exact cell_conj_mul_integral (intL L) hxO hx hy H1 H2 hu₁ hu₂ hg
end GlobalTheory.GKFactor.UnitaryInt
