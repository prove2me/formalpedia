-- Prove2me | solution 1 for GlobalTheory.CentralExt.exists_hom_to_kernel_eq_sq_on_kernel_of_central_ext_sl2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:58:40.872598+00:00
-- url     : https://prove2.me/submissions/152c8916-7ecd-4bee-9734-e952ad4e1abc

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
import Theorems.hex_73.hex_4a.Thm_GlobalTheory_CentralExt_exists_hom_sq
import Theorems.hex_d2.hex_2d.Thm_GlobalTheory_CentralExt_commutator_sl2_zmod
import Theorems.hex_7a.hex_5d.Thm_GlobalTheory_CentralExt_sq_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct commutatorElement
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.CentralExt
namespace GlobalTheory.CentralExt
theorem _root_.solution : ∀ (l n m : ℕ), l.Prime → 0 < m → Nat.Coprime m (6 * l) → ∀ (E : Type) [Group E] (π : E →* Matrix.SpecialLinearGroup (Fin 2) (ZMod m)), Function.Surjective π → π.ker ≤ Subgroup.center E → (∀ x ∈ π.ker, x ^ (l ^ n) = 1) → ∃ ψ : E →* E, (∀ e, ψ e ∈ π.ker) ∧ ∀ x ∈ π.ker, ψ x = x ^ 2 := by
  intro l n m hl hm hc E _ π hs hcen hk
  exact exists_hom_sq π hs
    (commutator_sl2_zmod m (Nat.Coprime.coprime_dvd_right (dvd_mul_right 6 l) hc)) hcen
    (sq_eq_one l n hl m hm hc E π hs hcen hk)
end GlobalTheory.CentralExt
