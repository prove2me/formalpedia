-- Prove2me | solution 1 for NagataFactoriality.dvd_of_mul_eq_prime_factors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:00:12.083648+00:00
-- url     : https://prove2.me/submissions/87237c5b-cefc-42e6-855e-54f0c70072ed

import Definitions.hex_dc.hex_21.Def_NagataFactoriality_Localization_Properties
import Definitions.hex_b1.hex_ed.Def_NagataFactoriality_Localization_IsLocalization
import Definitions.hex_38.hex_4e.Def_NagataFactoriality_Basic_UFD
import Definitions.hex_05.hex_74.Def_NagataFactoriality_Nagata_Lemmas
import Theorems.hex_eb.hex_21.Thm_NagataFactoriality_IsLocalization_map_eq_zero_iff
import Theorems.hex_93.hex_db.Thm_NagataFactoriality_Localization_den_mul_mk
import Theorems.hex_c5.hex_62.Thm_NagataFactoriality_Localization_mk_mul_den
import Theorems.hex_eb.hex_6c.Thm_NagataFactoriality_Localization_mk_mul_mk
import Theorems.hex_89.hex_82.Thm_NagataFactoriality_Localization_mk_mul_of
import Theorems.hex_48.hex_6a.Thm_NagataFactoriality_Localization_mk_one
import Theorems.hex_c3.hex_f6.Thm_NagataFactoriality_Localization_of_add
import Theorems.hex_85.hex_da.Thm_NagataFactoriality_Localization_of_eq_zero_iff
import Theorems.hex_04.hex_68.Thm_NagataFactoriality_Localization_of_mul
import Theorems.hex_07.hex_aa.Thm_NagataFactoriality_Localization_of_mul_mk
import Theorems.hex_8a.hex_a7.Thm_NagataFactoriality_Localization_of_neg
import Theorems.hex_10.hex_4c.Thm_NagataFactoriality_Localization_of_one
import Theorems.hex_1f.hex_55.Thm_NagataFactoriality_Localization_of_zero
import Theorems.hex_32.hex_04.Thm_NagataFactoriality_associated_of_irreducible_of_dvd
import Theorems.hex_d0.hex_6f.Thm_NagataFactoriality_associated_symm
import Theorems.hex_58.hex_d2.Thm_NagataFactoriality_dvd_of_associated
import Theorems.hex_68.hex_cf.Thm_NagataFactoriality_listProd_cons
import Theorems.hex_2c.hex_ba.Thm_NagataFactoriality_listProd_nil
import Theorems.hex_26.hex_cc.Thm_NagataFactoriality_prime_irreducible
import Theorems.hex_d2.hex_27.Thm_P2M_NagataFactoriality_IsLocalization_isUnit_mk__of_mem_b89487295096
import Theorems.hex_16.hex_3c.Thm_P2M_NagataFactoriality_IsLocalization_map_mul_mk__468d7c4e3210
import Theorems.hex_10.hex_08.Thm_P2M_NagataFactoriality_IsLocalization_mk__mul_map_9c61a4ca4225
import Theorems.hex_06.hex_b9.Thm_P2M_NagataFactoriality_IsLocalization_mk__one_c35a0e31849c
attribute [local simp] NagataFactoriality.IsLocalization.map_eq_zero_iff
attribute [local simp] NagataFactoriality.Localization.den_mul_mk
attribute [local simp] NagataFactoriality.Localization.mk_mul_den
attribute [local simp] NagataFactoriality.Localization.mk_mul_mk
attribute [local simp] NagataFactoriality.Localization.mk_mul_of
attribute [local simp] NagataFactoriality.Localization.mk_one
attribute [local simp] NagataFactoriality.Localization.of_add
attribute [local simp] NagataFactoriality.Localization.of_eq_zero_iff
attribute [local simp] NagataFactoriality.Localization.of_mul
attribute [local simp] NagataFactoriality.Localization.of_mul_mk
attribute [local simp] NagataFactoriality.Localization.of_neg
attribute [local simp] NagataFactoriality.Localization.of_one
attribute [local simp] NagataFactoriality.Localization.of_zero
attribute [local simp] NagataFactoriality.listProd_cons
attribute [local simp] NagataFactoriality.listProd_nil
attribute [local simp] P2M_NagataFactoriality_IsLocalization_isUnit_mk__of_mem_b89487295096
attribute [local simp] P2M_NagataFactoriality_IsLocalization_map_mul_mk__468d7c4e3210
attribute [local simp] P2M_NagataFactoriality_IsLocalization_mk__mul_map_9c61a4ca4225
attribute [local simp] P2M_NagataFactoriality_IsLocalization_mk__one_c35a0e31849c



set_option autoImplicit false
open NagataFactoriality
namespace NagataFactoriality
theorem _root_.solution {α : Type*} [CommRing α] [IsDomain α]
    {f : Multiset α} (hf : ∀ q ∈ f, Prime q) {p a c : α} (hp : Irreducible p)
    (hnot : ∀ q ∈ f, ¬ p ∣ q) (hEq : f.prod * a = p * c) : p ∣ a := by
  have hmain :
      ∀ g : Multiset α, (∀ q ∈ g, Prime q) → (∀ q ∈ g, ¬ p ∣ q) →
        ∀ {d : α}, g.prod * a = p * d → p ∣ a := by
    intro g
    refine Multiset.induction_on g ?_ ?_
    · intro hg hnotg d hEqg
      refine ⟨d, ?_⟩
      simpa using hEqg
    · intro q qs ih hqs hnotqs d hEqqs
      have hq : Prime q := hqs q (by simp)
      have htail : ∀ r ∈ qs, Prime r := by
        intro r hr
        exact hqs r (by simp [hr])
      have htailNot : ∀ r ∈ qs, ¬ p ∣ r := by
        intro r hr
        exact hnotqs r (by simp [hr])
      have hqNot : ¬ p ∣ q := hnotqs q (by simp)
      have hq_dvd : q ∣ p * d := by
        refine ⟨qs.prod * a, ?_⟩
        simpa [mul_assoc] using hEqqs.symm
      rcases hq.2.2 p d hq_dvd with hqp | hqc
      · have hqIrred : Irreducible q := prime_irreducible hq
        have hassoc : Associated q p := associated_of_irreducible_of_dvd hqIrred hp hqp
        exact False.elim (hqNot (dvd_of_associated (associated_symm hassoc)))
      · rcases hqc with ⟨e, hd⟩
        have hq0 : q ≠ 0 := hq.ne_zero
        have hEq' : q * (qs.prod * a) = q * (p * e) := by
          calc
            q * (qs.prod * a) = (q ::ₘ qs).prod * a := by simp [mul_assoc]
            _ = p * d := hEqqs
            _ = p * (q * e) := by rw [hd]
            _ = q * (p * e) := by ac_rfl
        have hcancel : qs.prod * a = p * e := mul_left_cancel₀ hq0 hEq'
        exact ih htail htailNot hcancel
  exact hmain f hf hnot hEq
end NagataFactoriality
