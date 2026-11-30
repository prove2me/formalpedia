-- Prove2me | solution 1 for GlobalTheory.SatForm.one_tmul_mem_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:03.152721+00:00
-- url     : https://prove2.me/submissions/16bea00b-1d4b-4c0a-becc-9521e4a37ee7

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Theorems.hex_c3.hex_34.Thm_GlobalTheory_SatForm_isLocalizedModule_mk
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
namespace GlobalTheory.SatForm
theorem _root_.solution (W : Submodule O M)
    (hW : ∀ (c : O) (x : M), c ≠ 0 → c • x ∈ W → x ∈ W) (y : M) :
    (1 : C) ⊗ₜ[O] y ∈ Submodule.span C (TensorProduct.mk O C M 1 '' W) ↔ y ∈ W := by
  constructor
  · intro hy
    have key : ∀ z ∈ Submodule.span C (TensorProduct.mk O C M 1 '' W),
        ∃ (s : O) (w : M), s ≠ 0 ∧ w ∈ W ∧ s • z = (1 : C) ⊗ₜ w := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨1, w, one_ne_zero, hw, by simp⟩
      | zero => exact ⟨1, 0, one_ne_zero, W.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨s, w, hs, hw, hsx⟩ := hx
        obtain ⟨t, u, ht, hu, hty⟩ := hy
        refine ⟨s * t, t • w + s • u, mul_ne_zero hs ht,
          W.add_mem (W.smul_mem _ hw) (W.smul_mem _ hu), ?_⟩
        have e1 : (s * t) • x = (1 : C) ⊗ₜ (t • w) := by
          rw [mul_comm, mul_smul, hsx, TensorProduct.tmul_smul]
        have e2 : (s * t) • y = (1 : C) ⊗ₜ (s • u) := by
          rw [mul_smul, hty, TensorProduct.tmul_smul]
        rw [smul_add, e1, e2, TensorProduct.tmul_add]
      | smul a x _ hx =>
        obtain ⟨s, w, hs, hw, hsx⟩ := hx
        obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (nonZeroDivisors O) a
        refine ⟨(d : O) * s, b • w, mul_ne_zero (nonZeroDivisors.ne_zero d.2) hs,
          W.smul_mem _ hw, ?_⟩
        rw [smul_comm, mul_smul, hsx, ← algebraMap_smul C (d : O), smul_smul, hbd,
          algebraMap_smul, TensorProduct.tmul_smul]
    obtain ⟨s, w, hs, hw, h⟩ := key _ hy
    rw [← TensorProduct.tmul_smul] at h
    haveI := isLocalizedModule_mk (O := O) (C := C) M
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors O)
      (f := TensorProduct.mk O C M 1) (x₁ := s • y) (x₂ := w) h
    have hc' : (c : O) • s • y = (c : O) • w := hc
    refine hW ((c : O) * s) y (mul_ne_zero (nonZeroDivisors.ne_zero c.2) hs) ?_
    rw [mul_smul, hc']
    exact W.smul_mem _ hw
  · intro hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩
end GlobalTheory.SatForm
