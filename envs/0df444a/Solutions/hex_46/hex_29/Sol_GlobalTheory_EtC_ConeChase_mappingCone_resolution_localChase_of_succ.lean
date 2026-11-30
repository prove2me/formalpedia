-- Prove2me | solution 1 for GlobalTheory.EtC.ConeChase.mappingCone_resolution_localChase_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:46:30.959714+00:00
-- url     : https://prove2.me/submissions/d32c9824-0778-403a-99e1-95e7013ddb52

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeResolutionLocalChaseOnSupport
import Theorems.hex_59.hex_db.Thm_GlobalTheory_EtC_ConeChase_map_comp
import Theorems.hex_18.hex_8b.Thm_GlobalTheory_EtC_ConeChase_map_congr
import Theorems.hex_68.hex_c8.Thm_GlobalTheory_EtC_ConeChase_map_zero_hom
import Theorems.hex_7f.hex_cd.Thm_P2M_GlobalTheory_EtC_ConeChase_map_add__561d944f168a
import Theorems.hex_ec.hex_f0.Thm_P2M_GlobalTheory_EtC_ConeChase_map_neg__822aaaae8d68
import Theorems.hex_3f.hex_cf.Thm_P2M_GlobalTheory_EtC_ConeChase_map_zero__8c5d6658524f
import Theorems.hex_4e.hex_84.Thm_GlobalTheory_EtC_ConeChase_res_add
import Theorems.hex_fa.hex_27.Thm_GlobalTheory_EtC_ConeChase_res_zero
import Theorems.hex_63.hex_af.Thm_GlobalTheory_EtC_ConeChase_res_map
import Theorems.hex_25.hex_ce.Thm_GlobalTheory_EtC_ConeChase_res_comp
import Theorems.hex_fd.hex_76.Thm_P2M_GlobalTheory_EtC_ConeChase_comm__8ee383bdfe5c
import Theorems.hex_20.hex_b0.Thm_GlobalTheory_EtC_SuppAcyc_map_comp
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_T_chosenInjectiveResolution_etaleSheaf_properties
import Theorems.hex_30.hex_a2.Thm_GlobalTheory_T_etaleLocal_property_calculus_rules
import Theorems.hex_07.hex_c8.Thm_P2M_GlobalTheory_EtC_SuppAcyc_map_zero__19ed899b4c98


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeChase
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ConeChase
theorem _root_.solution (E : Spc) {F G : Shv R} (φ : F ⟶ G)
    (hφ : ∀ U : Scheme.{0}, Nonempty (Sx E 0 U) → Function.Bijective (Sec.map φ (U := U)))
    (U : Scheme.{0}) (hU : Nonempty (Sx E 0 U)) (m n k l : ℤ) (hm : m + 1 = n) (hk : n + 1 = k) (hl : k + 1 = l)
    (b₁ : Sec ((res R F).X k) U) (b₂ : Sec ((res R G).X n) U)
    (h₁ : Sec.map ((res R F).d k l) b₁ = 0)
    (h₂ : Sec.map ((resMap R φ).f k) b₁ + Sec.map ((res R G).d n k) b₂ = 0) :
    Loc U fun V g => ∃ (a₁ : Sec ((res R F).X n) V) (a₂ : Sec ((res R G).X m) V),
      Sec.map ((res R F).d n k) a₁ = -Sec.res g b₁ ∧
      Sec.map ((resMap R φ).f n) a₁ + Sec.map ((res R G).d m n) a₂ = Sec.res g b₂ := by
  obtain ⟨Lall, Lmono, -, -, Ltrans, -, -⟩ := GlobalTheory.T.etaleLocal_property_calculus_rules
  have hι := ((GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties R F).2.2.2.2.2.2.2 G φ).2
  have hd := (GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties R F).2.2.2.2.2.2.1
  rcases lt_or_ge n 0 with hn | hn
  · have hb₂ : b₂ = 0 := ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R G U).2.2.2 n hn).elim _ _
    have hb₁ : b₁ = 0 := by
      rcases lt_or_ge k 0 with hk0 | hk0
      · exact ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R F U).2.2.2 k hk0).elim _ _
      · obtain rfl : k = 0 := by omega
        obtain rfl : l = 1 := by omega
        obtain ⟨s, rfl⟩ := ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R F U).1 b₁).1 h₁
        rw [hb₂, map_zero', add_zero, ← map_comp, map_congr hι, map_comp] at h₂
        have h3 : Sec.map φ s = 0 := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R G U).2.1 (by rw [h₂, map_zero'])
        have h4 : s = 0 := (hφ U hU).1 (by rw [h3, map_zero'])
        rw [h4, map_zero']
    refine Lall _ _ fun V g => ⟨0, 0, ?_, ?_⟩
    · rw [hb₁, map_zero', res_zero, neg_zero]
    · rw [hb₂, map_zero', map_zero', res_zero, add_zero]
  · apply Ltrans
    refine Lmono _ _ _ ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R F U).2.2.1 n k l (by omega) hk b₁ hl h₁) ?_
    rintro V g ⟨y, hy⟩
    have hc : Sec.map ((res R G).d n k) (Sec.res g b₂ + Sec.map ((resMap R φ).f n) y) = 0 := by
      rw [map_add', comm', hy, ← res_map, ← res_map, ← res_add, add_comm, h₂, res_zero]
    rcases lt_or_eq_of_le hn with hn' | hn'
    · refine Lmono _ _ _ ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R G V).2.2.1 m n k hn' hm _ hk hc) ?_
      rintro W j ⟨z, hz⟩
      refine ⟨-Sec.res j y, z, ?_, ?_⟩
      · rw [map_neg', ← res_map, hy, res_comp]
      · rw [hz, map_neg', res_add, res_map, res_comp]; abel
    · subst hn'
      obtain rfl : k = 1 := by omega
      obtain ⟨s, hs⟩ := ((GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R G V).1 _).1 hc
      obtain ⟨x⟩ := hU
      obtain ⟨t, rfl⟩ := (hφ V ⟨Sx.res g x⟩).2 s
      refine Lall _ _ fun W j => ⟨Sec.res j (-y + Sec.map (resι R F) t), 0, ?_, ?_⟩
      · rw [← res_map, map_add', map_neg', hy, ← map_comp, map_congr hd, map_zero_hom, add_zero, res_comp]
        exact map_neg _ _
      · rw [map_zero', add_zero, ← res_map, map_add', map_neg', ← map_comp, map_congr hι, map_comp, hs, res_comp]
        congr 1
        abel
end GlobalTheory.EtC.ConeChase
