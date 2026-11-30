-- Prove2me | solution 1 for GlobalTheory.CentralExt.exists_hom_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:30:50.159025+00:00
-- url     : https://prove2.me/submissions/c9d01d62-ba2e-47f8-8d63-4aa5ab18fce0

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
import Theorems.hex_97.hex_f2.Thm_GlobalTheory_CentralExt_exists_ker_mul_commutator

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
theorem _root_.solution {E G : Type*} [Group E] [Group G] (π : E →* G)
    (hs : Function.Surjective π) (hG : commutator G = ⊤) (hc : π.ker ≤ Subgroup.center E)
    (h2 : ∀ x ∈ π.ker, x ∈ commutator E → x ^ 2 = 1) :
    ∃ ψ : E →* E, (∀ e, ψ e ∈ π.ker) ∧ ∀ x ∈ π.ker, ψ x = x ^ 2 := by
  choose a ha c hcm hac using exists_ker_mul_commutator π hs hG
  have key : ∀ e, ∀ b ∈ π.ker, ∀ d ∈ commutator E, e = b * d → a e ^ 2 = b ^ 2 := by
    intro e b hb d hd he
    have h3 : b⁻¹ * a e = d * (c e)⁻¹ := by
      have h4 : a e = b * d * (c e)⁻¹ := by
        rw [← he, eq_mul_inv_iff_mul_eq]; exact (hac e).symm
      rw [h4]; group
    have h5 := h2 (b⁻¹ * a e) (mul_mem (inv_mem hb) (ha e))
      (h3 ▸ mul_mem hd (inv_mem (hcm e)))
    have hcomm : Commute b⁻¹ (a e) :=
      ((Subgroup.mem_center_iff.1 (hc (ha e))) b⁻¹)
    rw [hcomm.mul_pow, inv_pow, inv_mul_eq_one] at h5
    exact h5.symm
  refine ⟨MonoidHom.mk' (fun e => a e ^ 2) ?_, fun e => (by exact pow_mem (ha e) 2), fun x hx => ?_⟩
  · intro e f
    have hcomm : Commute (a e) (a f) := ((Subgroup.mem_center_iff.1 (hc (ha f))) (a e))
    rw [← hcomm.mul_pow]
    refine key (e * f) _ (mul_mem (ha e) (ha f)) (c e * c f) (mul_mem (hcm e) (hcm f)) ?_
    have h6 : c e * a f = a f * c e := ((Subgroup.mem_center_iff.1 (hc (ha f))) (c e))
    calc e * f = a e * c e * (a f * c f) := by rw [← hac e, ← hac f]
      _ = a e * (c e * a f) * c f := by group
      _ = a e * a f * (c e * c f) := by rw [h6]; group
  · exact key x x hx 1 (one_mem _) (mul_one x).symm
end GlobalTheory.CentralExt
