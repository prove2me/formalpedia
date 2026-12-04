-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_BrKer_le_of_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:36.62922+00:00
-- url     : https://prove2.me/submissions/c26fd9e7-12eb-4ce0-9d81-b78b5b3d677f

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Theorems.hex_e7.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrKer_le_mul
import Theorems.hex_4a.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrKer_prime
import Theorems.hex_15.hex_55.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_of_quotient
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_34.hex_d5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_mul
import Theorems.hex_c3.hex_9a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_smul_eq_zero
import Theorems.hex_ef.hex_c6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_normal_index_eq_prime
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_7b.hex_db.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_of_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (l : ℕ) (hl : l.Prime) (k : ℕ) :
    ∀ (K L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → FiniteDimensional ℚ_[p] L →
      ∀ h : K ≤ L, (subG p K L).Normal → degLK p K L = l ^ k →
        Finite (BrKer h) ∧ Nat.card (BrKer h) ≤ l ^ k := by
  have : Fact l.Prime := ⟨hl⟩
  induction k with
  | zero =>
    intro K L hK hL h hn hd
    have hs : Subsingleton (BrKer h) := ⟨fun x y => by
      have h0 : ∀ z : BrKer h, z = 0 := fun z => Subtype.ext (by
        have := degLK_smul_eq_zero hL h z.1 z.2
        rwa [hd, pow_zero, one_smul] at this)
      rw [h0 x, h0 y]⟩
    exact ⟨inferInstance, by rw [Nat.card_unique]; simp⟩
  | succ k ih =>
    intro K L hK hL h hn hd
    have hfin := finite_GalLK (K := K) hL
    have hcard : Nat.card (GalLK p K L) = l ^ (k + 1) := hd
    have hnt : Nontrivial (GalLK p K L) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      exact Nat.one_lt_pow (Nat.succ_ne_zero k) hl.one_lt
    obtain ⟨N, hN, hNi⟩ := exists_normal_index_eq_prime l (IsPGroup.of_card hcard)
    obtain ⟨K', h1, h2, h3, h4, h5⟩ := exists_field_of_quotient hK hL h N
    have hn1 : (subG p K K').Normal := by rw [h4]; infer_instance
    have hn2 : (subG p K' L).Normal := subG_normal_of_le h1 h hn
    have hd1 : degLK p K K' = l := h5.trans hNi
    have hd2 : degLK p K' L = l ^ k := by
      have := degLK_mul h1 h2
      rw [hd, hd1, pow_succ'] at this
      exact (Nat.eq_of_mul_eq_mul_left hl.pos this).symm
    have hc1 : Nat.card (BrKer h1) = l := by
      rw [card_BrKer_prime hK h3 h1 (hd1 ▸ hl), hd1]
    have hf1 : Finite (BrKer h1) := Nat.finite_of_card_ne_zero (hc1 ▸ hl.ne_zero)
    obtain ⟨hf2, hc2⟩ := ih K' L h3 hL h2 hn2 hd2
    obtain ⟨hf, hc⟩ := card_BrKer_le_mul h1 h2 hf1 hf2
    refine ⟨hf, hc.trans ?_⟩
    rw [hc1, pow_succ']
    exact Nat.mul_le_mul_left _ hc2
end ReciprocityTheory.DiscreteGroups.LocalClassField
