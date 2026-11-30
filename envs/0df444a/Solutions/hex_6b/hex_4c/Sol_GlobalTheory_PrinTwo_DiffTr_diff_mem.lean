-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffTr.diff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:56:39.777008+00:00
-- url     : https://prove2.me/submissions/9ac837cd-449e-441c-b48d-b23f787107d1

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
import Theorems.hex_eb.hex_fc.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ball_iff
import Theorems.hex_81.hex_99.Thm_GlobalTheory_PrinTwo_DiffTr_apply_out
import Theorems.hex_86.hex_70.Thm_GlobalTheory_PrinTwo_DiffTr_finite_image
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
theorem _root_.solution (Φ : k → ℂ) (hΦ : IsLC Φ) (hR : IsEvRad Φ) (y : k) :
    (fun x => Φ (x + y) - Φ x) ∈ elemSpan k := by
  classical
  obtain ⟨r, hr⟩ := hΦ
  obtain ⟨R, hRad⟩ := hR
  let mk : k → k ⧸ ballSub r := QuotientAddGroup.mk
  let f : k ⧸ ballSub r → ℂ := fun q => Φ (Quotient.out q)
  have hf : ∀ x, f (mk x) = Φ x := apply_out r Φ hr
  have hmk : ∀ a b : k, mk (a + b) = mk a + mk b := fun a b => rfl
  have hmks : ∀ a b : k, mk (a - b) = mk a - mk b := fun a b => rfl
  have hout' : ∀ q : k ⧸ ballSub r, mk (Quotient.out q) = q := fun q => QuotientAddGroup.out_eq' q
  obtain ⟨γ, hRγ, hy⟩ : ∃ γ : ValueGroupWithZero k, valuation k (R : k) ≤ γ ∧ valuation k y ≤ γ :=
    ⟨max (valuation k (R : k)) (valuation k y), le_max_left _ _, le_max_right _ _⟩
  have hfin := finite_image r γ
  let S := hfin.toFinset
  have hmemS : ∀ q, q ∈ S ↔ ∃ x, valuation k x ≤ γ ∧ mk x = q := by
    intro q; simp [S, mk]
  have hBy : ∀ x, valuation k x ≤ γ → valuation k (x + y) ≤ γ :=
    fun x hx => (valuation k).map_add_le hx hy
  have hBy' : ∀ x, valuation k x ≤ γ → valuation k (x - y) ≤ γ := fun x hx =>
    (valuation k).map_add_le hx (show valuation k (-y) ≤ γ by rwa [Valuation.map_neg])
      |>.trans_eq' (by rw [sub_eq_add_neg])
  have hS : ∀ q, q + mk y ∈ S ↔ q ∈ S := by
    intro q
    rw [hmemS, hmemS]
    constructor
    · rintro ⟨x, hx, hxq⟩
      refine ⟨x - y, hBy' x hx, ?_⟩
      rw [hmks, hxq]; abel
    · rintro ⟨x, hx, rfl⟩; exact ⟨x + y, hBy x hx, hmk x y⟩
  have hsum : ∑ q ∈ S, (f (q + mk y) - f q) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_nbij' (fun q => q + mk y) (fun q => q - mk y)
      (fun q hq => (hS q).2 hq) (fun q hq => (hS (q - mk y)).1 (by simpa using hq))
      (fun q _ => by simp) (fun q _ => by simp) (fun q _ => rfl)
  have hvanish : ∀ x, ¬ valuation k x ≤ γ → Φ (x + y) - Φ x = 0 := by
    intro x hx
    rw [not_le] at hx
    have hxy : valuation k (x + y) = valuation k x := by
      rw [add_comm]; exact Valuation.map_add_eq_of_lt_right _ (lt_of_le_of_lt hy hx)
    rw [sub_eq_zero]
    exact (hRad x (x + y) (lt_of_le_of_lt hRγ hx) hxy.symm).symm
  have heq : (fun x => Φ (x + y) - Φ x) =
      ∑ q ∈ S, (f (q + mk y) - f q) • elemDiff (Quotient.out q) (Quotient.out (0 : k ⧸ ballSub r)) r := by
    funext x
    rw [Finset.sum_apply]
    have hind : ∀ c : k, (ball c r).indicator (1 : k → ℂ) x = if mk x = mk c then 1 else 0 := by
      intro c
      rw [Set.indicator_apply]
      simp only [mem_ball_iff, Pi.one_apply]
      rfl
    simp only [Pi.smul_apply, elemDiff, Pi.sub_apply, hind, hout', smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    have hval : f (mk x + mk y) - f (mk x) = Φ (x + y) - Φ x := by
      rw [← hmk, hf, hf]
    split_ifs with hxS
    · exact hval.symm
    · have hxB : ¬ valuation k x ≤ γ := fun hB => hxS ((hmemS _).2 ⟨x, hB, rfl⟩)
      exact hvanish x hxB
  rw [heq]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨(Quotient.out q, Quotient.out (0 : k ⧸ ballSub r), r), rfl⟩
end GlobalTheory.PrinTwo.DiffTr
