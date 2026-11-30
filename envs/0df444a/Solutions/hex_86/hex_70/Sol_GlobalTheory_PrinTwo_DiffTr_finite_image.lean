-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffTr.finite_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:55.480304+00:00
-- url     : https://prove2.me/submissions/a3753c61-a2c7-4d4b-af0c-b7090305a054

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
import Theorems.hex_f9.hex_26.Thm_GlobalTheory_PrinTwo_DiffTr_isOpen_le
import Theorems.hex_eb.hex_fc.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ball_iff
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffTr
theorem _root_.solution (r : kˣ) (γ : ValueGroupWithZero k) :
    ((QuotientAddGroup.mk : k → k ⧸ ballSub r) '' {x | valuation k x ≤ γ}).Finite := by
  have hcov : {x : k | valuation k x ≤ γ} ⊆
      ⋃ c ∈ {x : k | valuation k x ≤ γ}, ball c r := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, by simp [ball]⟩
  have hopen : ∀ c ∈ {x : k | valuation k x ≤ γ}, IsOpen (ball c r) := by
    intro c _
    have h0 : valuation k (r : k) ≠ 0 := by simp
    exact (isOpen_le _ h0).preimage (continuous_sub_right c)
  obtain ⟨t, -, ht, hBt⟩ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall k γ).elim_finite_subcover_image hopen hcov
  refine (ht.image (QuotientAddGroup.mk : k → k ⧸ ballSub r)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have := hBt hx
  simp only [Set.mem_iUnion] at this
  obtain ⟨c, hc, hxc⟩ := this
  exact ⟨c, hc, ((mem_ball_iff r x c).1 hxc).symm⟩
end GlobalTheory.PrinTwo.DiffTr
