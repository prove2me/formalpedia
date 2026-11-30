-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.relIndex_le_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:44.70221+00:00
-- url     : https://prove2.me/submissions/4a27e879-7f82-4d33-b279-edd8e29ea927

import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
import Theorems.hex_b4.hex_92.Thm_Formalism_L2_PairingIndexBounds_Mv_IsBichar_map_sub_left
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {k : Type*} [Field k] {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution (d : G' → G → k) (hd : IsBichar d) (M N : AddSubgroup G) (M' N' : AddSubgroup G')
    (h1 : ∀ y ∈ N', ∀ x ∈ M, x ∈ N → d y x = 1) (h2 : ∀ y ∈ N', (∀ x ∈ N, d y x = 1) → y ∈ M')
    (hfin : M.relIndex N ≠ 0) : M'.relIndex N' ≠ 0 ∧ M'.relIndex N' ≤ M.relIndex N := by
  classical
  have : (M.addSubgroupOf N).FiniteIndex := ⟨hfin⟩
  have : Finite (N ⧸ M.addSubgroupOf N) := AddSubgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (N ⧸ M.addSubgroupOf N)

  have hcl : ∀ y : N', ∀ n n' : N, (QuotientAddGroup.mk n : N ⧸ M.addSubgroupOf N) = QuotientAddGroup.mk n' →
      d y n = d y n' := by
    intro y n n' h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h3 := h1 y y.2 _ h (-n + n').2
    have e : (n' : G) = (n : G) + ((-n + n' : N) : G) := by
      simp
    rw [e, hd.2.2, h3, mul_one]
  let χ : (N' ⧸ M'.addSubgroupOf N') → (Multiplicative (N ⧸ M.addSubgroupOf N) →* k) := fun q' =>
    { toFun := fun q => d ((Quotient.out q' : N') : G') ((Quotient.out (Multiplicative.toAdd q) : N) : G)
      map_one' := by
        have := hcl (Quotient.out q') (Quotient.out (0 : N ⧸ M.addSubgroupOf N)) 0
          (by rw [QuotientAddGroup.out_eq']; rfl)
        simpa [IsBichar.map_zero_right hd] using this
      map_mul' := by
        intro q₁ q₂
        have := hcl (Quotient.out q') (Quotient.out (Multiplicative.toAdd q₁ + Multiplicative.toAdd q₂))
          (Quotient.out (Multiplicative.toAdd q₁) + Quotient.out (Multiplicative.toAdd q₂))
          (by rw [QuotientAddGroup.mk_add]; simp only [QuotientAddGroup.out_eq'])
        rw [AddSubgroup.coe_add, hd.2.2] at this
        exact this }
  have hχ : Function.Injective χ := by
    intro q₁ q₂ h
    have hall : ∀ x ∈ N, d (((Quotient.out q₁ : N') - Quotient.out q₂ : N') : G') x = 1 := by
      intro x hx
      have h3 := DFunLike.congr_fun h (Multiplicative.ofAdd (QuotientAddGroup.mk (⟨x, hx⟩ : N)))
      have e1 := hcl (Quotient.out q₁) (Quotient.out (QuotientAddGroup.mk (⟨x, hx⟩ : N) : N ⧸ M.addSubgroupOf N))
        ⟨x, hx⟩ (QuotientAddGroup.out_eq' _)
      have e2 := hcl (Quotient.out q₂) (Quotient.out (QuotientAddGroup.mk (⟨x, hx⟩ : N) : N ⧸ M.addSubgroupOf N))
        ⟨x, hx⟩ (QuotientAddGroup.out_eq' _)
      have h4 : d ((Quotient.out q₁ : N') : G') x = d ((Quotient.out q₂ : N') : G') x := by
        rw [← e1, ← e2]; exact h3
      rw [AddSubgroup.coe_sub, IsBichar.map_sub_left hd, h4, mul_inv_cancel₀ (hd.1 _ _)]
    have hm := h2 _ ((Quotient.out q₁ : N') - Quotient.out q₂ : N').2 hall
    rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂]
    symm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    convert hm using 1
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_sub]
    abel
  have hli : LinearIndependent k (fun q' => (χ q' : Multiplicative (N ⧸ M.addSubgroupOf N) → k)) :=
    (linearIndependent_monoidHom (Multiplicative (N ⧸ M.addSubgroupOf N)) k).comp χ hχ
  have hF : Finite (N' ⧸ M'.addSubgroupOf N') := hli.finite
  let _ := Fintype.ofFinite (N' ⧸ M'.addSubgroupOf N')
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_multiplicative, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hle
  refine ⟨?_, hle⟩
  change Nat.card (N' ⧸ M'.addSubgroupOf N') ≠ 0
  exact Nat.card_pos.ne'
end Formalism.L2.PairingIndexBounds.Mv
