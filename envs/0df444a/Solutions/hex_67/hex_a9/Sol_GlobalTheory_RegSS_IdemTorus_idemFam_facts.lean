-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.idemFam_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:05:27.612918+00:00
-- url     : https://prove2.me/submissions/03505460-a5d4-48de-806b-4cfdf3e5ffe5

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a4.hex_80.Thm_GlobalTheory_RegSS_adj_adj
import Theorems.hex_a8.hex_91.Thm_GlobalTheory_RegSS_adj_mul
import Theorems.hex_fc.hex_4c.Thm_GlobalTheory_RegSS_adj_zero
import Theorems.hex_1d.hex_5d.Thm_GlobalTheory_RegSS_commute_of_mem_genAlg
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
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution {σ : E →ₐ[F] E} {J : Matrix n n E} {γ : GL n E} (hR : IsRegular σ J γ)
    (hA : ClauseAlg σ J γ) {s : ℕ} {ε : Fin s → Matrix n n E} (h : IsIdemFamily σ J γ ε) :
    (∀ k, idemFam σ J ε k * idemFam σ J ε k = idemFam σ J ε k) ∧
    (∀ k l, k ≠ l → idemFam σ J ε k * idemFam σ J ε l = 0) ∧
    (∀ k, adj (σ : E →+* E) J (idemFam σ J ε k) = idemFam σ J ε k.swap) ∧
    ∀ k, (γ : Matrix n n E) * idemFam σ J ε k = idemFam σ J ε k * (γ : Matrix n n E) := by
  obtain ⟨hmem, -, hid, hor, had⟩ := h
  have hcomm : ∀ a b : Matrix n n E, a ∈ genAlg (γ : Matrix n n E) → b ∈ genAlg (γ : Matrix n n E) →
      a * b = b * a := fun a b ha hb =>
    congrArg Subtype.val (mul_comm (⟨a, ha⟩ : genAlg (γ : Matrix n n E)) ⟨b, hb⟩)
  have hmem' : ∀ k, idemFam σ J ε k ∈ genAlg (γ : Matrix n n E) := by
    intro k
    cases k with
    | inl i => exact hmem i
    | inr i => exact hA.2.2.2.2.1 _ (hmem i)
  refine ⟨?_, ?_, ?_, fun k => commute_of_mem_genAlg rfl (hmem' k)⟩
  · intro k
    cases k with
    | inl i => exact hid i
    | inr i =>
      simp only [idemFam, Sum.elim_inr]
      rw [← adj_mul _ hR.nondeg, hid]
  · intro k l hkl
    cases k with
    | inl i =>
      cases l with
      | inl j => exact hor i j (fun e => hkl (congrArg _ e))
      | inr j => exact had i j
    | inr i =>
      cases l with
      | inl j =>
        simp only [idemFam, Sum.elim_inl, Sum.elim_inr]
        rw [hcomm _ (ε j) (hA.2.2.2.2.1 _ (hmem i)) (hmem j), had]
      | inr j =>
        simp only [idemFam, Sum.elim_inr]
        rw [← adj_mul _ hR.nondeg, hor j i (fun e => hkl (congrArg _ e.symm)), adj_zero]
  · intro k
    cases k with
    | inl i => rfl
    | inr i => exact adj_adj _ hR.quad.invol hR.herm hR.nondeg _
end GlobalTheory.RegSS.IdemTorus
