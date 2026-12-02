-- Prove2me | solution 1 for Formalism.L2.G.Pend.adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:03.839974+00:00
-- url     : https://prove2.me/submissions/db040559-3156-4b48-b599-4c3a16f3a36a

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_df.hex_1f.Thm_Formalism_L2_G_Pend_mem_TT
import Theorems.hex_e3.hex_9d.Thm_Formalism_L2_G_Pend_sum_unfold
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))
include h1 hm
namespace Formalism.L2.G.Pend
theorem _root_.solution (S : A → Prop) (Rp : Finset A) (hRp : ∀ a ∈ Rp, S a)
    (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0)
    (hst : ∀ a, S a → 0 < Nat.card {γ : Γ // sm γ a = a})
    (R : A → A → Prop) (hR : ∀ γ a b, R a b → R (sm γ a) (sm γ b)) (hRS : ∀ a b, R a b → (S a ↔ S b))
    (up dn : A → Finset A) (hup : ∀ a, S a → ∀ b, b ∈ up a ↔ R a b) (hdn : ∀ b, S b → ∀ a, a ∈ dn b ↔ R a b)
    (φ : A → A → K) (hφ : ∀ γ a b, φ (sm γ a) (sm γ b) = φ a b) :
    ∑ a ∈ Rp, (Nat.card {γ : Γ // sm γ a = a} : K)⁻¹ * ∑ b ∈ up a, φ a b =
      ∑ b ∈ Rp, (Nat.card {γ : Γ // sm γ b = b} : K)⁻¹ * ∑ a ∈ dn b, φ a b := by
  have hL : ∀ a ∈ Rp, (Nat.card {γ : Γ // sm γ a = a} : K)⁻¹ * ∑ b ∈ up a, φ a b =
      ∑ b0 ∈ Rp.attach, (Nat.card {γ : Γ // sm γ a = a} : K)⁻¹ * ((Nat.card {γ : Γ // sm γ b0.1 = b0.1} : K)⁻¹ *
        ∑ γ ∈ TT sm h1 hm b0.1 (Nat.card_pos_iff.1 (hst b0.1 (hRp b0.1 b0.2))).2 (up a), φ a (sm γ b0.1)) := by
    intro a ha
    rw [sum_unfold sm h1 hm S Rp hRp hex hst (up a)
      (fun b hb => (hRS a b ((hup a (hRp a ha) b).1 hb)).1 (hRp a ha)) (φ a), Finset.mul_sum]
  have hRr : ∀ b ∈ Rp, (Nat.card {γ : Γ // sm γ b = b} : K)⁻¹ * ∑ a ∈ dn b, φ a b =
      ∑ a0 ∈ Rp.attach, (Nat.card {γ : Γ // sm γ b = b} : K)⁻¹ * ((Nat.card {γ : Γ // sm γ a0.1 = a0.1} : K)⁻¹ *
        ∑ γ ∈ TT sm h1 hm a0.1 (Nat.card_pos_iff.1 (hst a0.1 (hRp a0.1 a0.2))).2 (dn b), φ (sm γ a0.1) b) := by
    intro b hb
    rw [sum_unfold sm h1 hm S Rp hRp hex hst (dn b)
      (fun a ha => (hRS a b ((hdn b (hRp b hb) a).1 ha)).2 (hRp b hb)) (fun a => φ a b), Finset.mul_sum]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hRr, ← Finset.sum_attach Rp, ← Finset.sum_attach Rp, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [← mul_assoc, ← mul_assoc, mul_comm ((Nat.card {γ : Γ // sm γ a.1 = a.1} : K)⁻¹)]
  congr 1
  refine Finset.sum_nbij' (fun γ => γ⁻¹) (fun γ => γ⁻¹) ?_ ?_ (fun γ _ => inv_inv γ) (fun γ _ => inv_inv γ) ?_
  · intro γ hγ
    rw [mem_TT] at hγ ⊢
    have h2 := hR γ⁻¹ _ _ ((hup a.1 (hRp a.1 a.2) _).1 hγ)
    rw [sm_inv_sm sm h1 hm] at h2
    exact (hdn b.1 (hRp b.1 b.2) _).2 h2
  · intro γ hγ
    rw [mem_TT] at hγ ⊢
    have h2 := hR γ⁻¹ _ _ ((hdn b.1 (hRp b.1 b.2) _).1 hγ)
    rw [sm_inv_sm sm h1 hm] at h2
    exact (hup a.1 (hRp a.1 a.2) _).2 h2
  · intro γ _
    rw [← hφ γ⁻¹ a.1 (sm γ b.1), sm_inv_sm sm h1 hm]
end Formalism.L2.G.Pend
