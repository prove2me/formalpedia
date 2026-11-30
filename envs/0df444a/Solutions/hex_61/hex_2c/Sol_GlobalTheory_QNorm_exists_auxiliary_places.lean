-- Prove2me | solution 1 for GlobalTheory.QNorm.exists_auxiliary_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:34.827136+00:00
-- url     : https://prove2.me/submissions/3757036e-e1aa-4c89-8d4c-fede30d99fc6

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlaceIsSquareAndNotIsSquare
import Definitions.hex_ef.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberFieldStatement
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_b1.hex_0a.Thm_GlobalTheory_QNorm_exists_place_isSquare_and_not_isSquare
import Theorems.hex_46.hex_0a.Thm_GlobalTheory_QNorm_isSquare_mul_of_nonsquare_units
import Theorems.hex_3a.hex_5a.Thm_GlobalTheory_QNorm_mem_sUnits
import Theorems.hex_5d.hex_6f.Thm_GlobalTheory_QNorm_mem_sqSub
import Theorems.hex_7f.hex_2d.Thm_GlobalTheory_QNorm_relIndex_sqs_sUnits
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
namespace GlobalTheory.QNorm
open NumberField IsDedekindDomain in
open scoped WithZero in
private theorem relIndex_adjoinRoot_ne_zero_and_le_two {G : Type} [CommGroup G] (Q : Subgroup G) (d : G)
    (hd : d * d ∈ Q) :
    Q.relIndex (_root_.GlobalTheory.QNorm.adjoinRoot Q d hd) ≠ 0 ∧
      Q.relIndex (_root_.GlobalTheory.QNorm.adjoinRoot Q d hd) ≤ 2 := by
  by_cases hdQ : d ∈ Q
  · rw [Subgroup.relIndex_eq_one.2]
    · norm_num
    · rintro x (hx | hx)
      · exact hx
      · simpa using Q.mul_mem hx (Q.inv_mem hdQ)
  · have h2 : Q.relIndex (_root_.GlobalTheory.QNorm.adjoinRoot Q d hd) = 2 := by
      refine Subgroup.index_eq_two_iff.2 ⟨⟨d, Or.inr hd⟩, fun b => ?_⟩
      rw [xor_iff_iff_not, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul]
      have hsub : ∀ x : G, x ∈ Q → x * d ∈ Q → False := fun x hx hxd =>
        hdQ (by simpa using Q.mul_mem (Q.inv_mem hx) hxd)
      rcases b.2 with hb | hb
      · exact ⟨fun h h' => hsub _ h' h, fun h => absurd hb h⟩
      · exact ⟨fun _ h' => hsub _ h' hb, fun _ => hb⟩
    omega
open NumberField IsDedekindDomain in
open scoped WithZero in
private theorem valued_algebraMap_eq_one_of_mem_sUnits {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {x : Fˣ}
    (hx : x ∈ _root_.GlobalTheory.QNorm.sUnits F S) :
    Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1 := by
  rw [← (_root_.GlobalTheory.QNorm.mem_sUnits F S x).1 hx v hv]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : F)
open NumberField IsDedekindDomain in
open scoped WithZero in
private theorem isSquare_mul_iff_of_mem_sUnits {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : _root_.GlobalTheory.QNorm.admitted F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {x y : Fˣ} (hx : x ∈ _root_.GlobalTheory.QNorm.sUnits F S)
    (hy : y ∈ _root_.GlobalTheory.QNorm.sUnits F S) :
    IsSquare (algebraMap F (v.adicCompletion F) ((x * y : Fˣ) : F)) ↔
      (IsSquare (algebraMap F (v.adicCompletion F) (x : F)) ↔
        IsSquare (algebraMap F (v.adicCompletion F) (y : F))) := by
  have h2 : Valued.v (2 : v.adicCompletion F) = 1 := by
    have h := (hS v hv).1
    rw [← h, ← map_ofNat (algebraMap F (v.adicCompletion F)) 2]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (2 : F)
  have hx0 : algebraMap F (v.adicCompletion F) (x : F) ≠ 0 := by simp
  have hy0 : algebraMap F (v.adicCompletion F) (y : F) ≠ 0 := by simp
  rw [Units.val_mul, map_mul]
  set a := algebraMap F (v.adicCompletion F) (x : F)
  set b := algebraMap F (v.adicCompletion F) (y : F)
  constructor
  · intro hab
    constructor
    · intro ha
      have : b = a * b / a := by field_simp
      rw [this]; exact hab.div ha
    · intro hb
      have : a = a * b / b := by field_simp
      rw [this]; exact hab.div hb
  · intro h
    by_cases ha : IsSquare a
    · exact ha.mul (h.1 ha)
    · have hb : ¬ IsSquare b := fun hb => ha (h.2 hb)
      exact _root_.GlobalTheory.QNorm.isSquare_mul_of_nonsquare_units F v h2 a b
        (valued_algebraMap_eq_one_of_mem_sUnits hv hx) (valued_algebraMap_eq_one_of_mem_sUnits hv hy) ha hb
open NumberField IsDedekindDomain in
open scoped WithZero in
private theorem relIndex_sqSub_le_two_of_not_mem {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : _root_.GlobalTheory.QNorm.admitted F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    (_root_.GlobalTheory.QNorm.sqSub (algebraMap F (v.adicCompletion F))).relIndex
      (_root_.GlobalTheory.QNorm.sUnits F S) ≤ 2 := by
  by_cases h : _root_.GlobalTheory.QNorm.sUnits F S ≤ _root_.GlobalTheory.QNorm.sqSub (algebraMap F (v.adicCompletion F))
  · rw [Subgroup.relIndex_eq_one.2 h]; norm_num
  · obtain ⟨a, haG, haK⟩ := SetLike.not_le_iff_exists.1 h
    refine (Subgroup.index_eq_two_iff.2 ⟨⟨a, haG⟩, fun b => ?_⟩).le
    rw [xor_iff_iff_not, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      _root_.GlobalTheory.QNorm.mem_sqSub, _root_.GlobalTheory.QNorm.mem_sqSub,
      isSquare_mul_iff_of_mem_sUnits hS hv b.2 haG]
    rw [_root_.GlobalTheory.QNorm.mem_sqSub] at haK
    tauto
open NumberField IsDedekindDomain in
open scoped WithZero in
private theorem relIndex_iInf_sqSub_le_two_pow_card {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : _root_.GlobalTheory.QNorm.admitted F S)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : ∀ v ∈ T, v ∉ S) :
    (⨅ v ∈ T, _root_.GlobalTheory.QNorm.sqSub (algebraMap F (v.adicCompletion F))).relIndex
      (_root_.GlobalTheory.QNorm.sUnits F S) ≤ 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hvT ih =>
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hvT, pow_succ']
    exact Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul
      (relIndex_sqSub_le_two_of_not_mem hS (hT v (Finset.mem_insert_self v T)))
      (ih fun w hw => hT w (Finset.mem_insert_of_mem hw)))
end GlobalTheory.QNorm
end

set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
open GlobalTheory GlobalTheory.QNorm
open NumberField IsDedekindDomain
open scoped WithZero
namespace GlobalTheory.QNorm
namespace _root_.GlobalTheory.QNorm
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), _root_.GlobalTheory.QNorm.admitted F S → δ ∈ _root_.GlobalTheory.QNorm.sUnits F S → ¬ IsSquare (δ : F) → ∃ T : Finset (HeightOneSpectrum (𝓞 F)), Disjoint S T ∧ T.card + 1 = S.card + Fintype.card (InfinitePlace F) ∧ (∀ v ∈ T, IsSquare (algebraMap F (v.adicCompletion F) δ)) ∧ ∀ A : Finset (HeightOneSpectrum (𝓞 F)), ∃ u ∈ _root_.GlobalTheory.QNorm.sUnits F S, ∀ v ∈ T, (IsSquare (algebraMap F (v.adicCompletion F) u) ↔ v ∉ A) := by
  intro F _ _ δ S hS hδ hsq
  classical
  have hQ := _root_.GlobalTheory.QNorm.relIndex_sqs_sUnits F S
  set G := _root_.GlobalTheory.QNorm.sUnits F S with hGdef
  set n := S.card + Fintype.card (InfinitePlace F) with hndef
  set Q := _root_.GlobalTheory.QNorm.sqs G with hQdef
  have hQmap : ∀ u : Fˣ, u ∈ Q ↔ ∃ a ∈ G, a ^ 2 = u := fun u => by
    rw [hQdef]; unfold _root_.GlobalTheory.QNorm.sqs; rw [Subgroup.mem_map]; rfl
  have hQG : Q ≤ G := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := (hQmap x).1 hx
    exact G.pow_mem ha 2
  have hQmem : ∀ u : Fˣ, u ∈ G → IsSquare (u : F) → u ∈ Q := by
    rintro u hu ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by simpa using hr)
    refine (hQmap u).2 ⟨Units.mk0 r hr0, ?_, ?_⟩
    · rw [hGdef, _root_.GlobalTheory.QNorm.mem_sUnits]
      intro v hv
      have h := (_root_.GlobalTheory.QNorm.mem_sUnits F S u).1 hu v hv
      rw [hr, map_mul, ← sq] at h
      simpa using (pow_eq_one_iff.1 h).resolve_right two_ne_zero
    · ext
      simp [hr, sq]
  have hn : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0, pow_zero, Subgroup.relIndex_eq_one] at hQ
    obtain ⟨a, -, ha⟩ := (hQmap δ).1 (hQ hδ)
    exact hsq ⟨a, by rw [← ha]; simp [sq]⟩
  have hdd : δ * δ ∈ Q := (hQmap _).2 ⟨δ, hδ, sq δ⟩
  obtain ⟨hQA0, hQA⟩ := relIndex_adjoinRoot_ne_zero_and_le_two Q δ hdd
  have key : ∀ k, k + 1 ≤ n → ∃ T : Finset (HeightOneSpectrum (𝓞 F)), Disjoint S T ∧
      T.card = k ∧ (∀ v ∈ T, IsSquare (algebraMap F (v.adicCompletion F) δ)) ∧
      ∀ A : Finset (HeightOneSpectrum (𝓞 F)), ∃ u ∈ G, ∀ v ∈ T,
        (IsSquare (algebraMap F (v.adicCompletion F) u) ↔ v ∉ A) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, Finset.disjoint_empty_right S, rfl, by simp, fun _ => ⟨1, G.one_mem, by simp⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hST, hTk, hTδ, hTpat⟩ := ih (by omega)
      have hTS : ∀ v ∈ T, v ∉ S := fun v hv hvS => Finset.disjoint_left.1 hST hvS hv
      set KT := ⨅ v ∈ T, _root_.GlobalTheory.QNorm.sqSub (algebraMap F (v.adicCompletion F)) with hKTdef
      have hKT : KT.relIndex G ≤ 2 ^ k := hTk ▸ relIndex_iInf_sqSub_le_two_pow_card hS T hTS
      have hex : ∃ u ∈ KT ⊓ G, u ∉ _root_.GlobalTheory.QNorm.adjoinRoot Q δ hdd := by
        by_contra hcon
        push_neg at hcon
        have hQK : Q ≤ KT ⊓ G := by
          refine le_inf (fun x hx => ?_) hQG
          obtain ⟨a, -, rfl⟩ := (hQmap x).1 hx
          rw [hKTdef, Subgroup.mem_iInf]
          intro v
          rw [Subgroup.mem_iInf]
          intro _
          rw [_root_.GlobalTheory.QNorm.mem_sqSub]
          exact ⟨algebraMap F (v.adicCompletion F) (a : F), by simp [sq]⟩
        have h1 := Subgroup.relIndex_mul_relIndex Q (KT ⊓ G) G hQK inf_le_right
        rw [Subgroup.inf_relIndex_right, hQ] at h1
        have h2 : Q.relIndex (KT ⊓ G) ≤ 2 :=
          (Subgroup.relIndex_le_of_le_right (fun u hu => hcon u hu) hQA0).trans hQA
        have h3 : 2 ^ n ≤ 2 * 2 ^ k := h1 ▸ Nat.mul_le_mul h2 hKT
        have h4 : 2 * 2 ^ k < 2 ^ n := by
          rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨u, ⟨huK, huG⟩, huA⟩ := hex
      have huK' : ∀ v ∈ T, IsSquare (algebraMap F (v.adicCompletion F) u) := by
        intro v hv
        have huK2 : u ∈ KT := huK
        rw [hKTdef, Subgroup.mem_iInf] at huK2
        have h := huK2 v
        rw [Subgroup.mem_iInf] at h
        exact (_root_.GlobalTheory.QNorm.mem_sqSub _ u).1 (h hv)
      have hnu : ¬ IsSquare (u : F) := fun h => huA (Or.inl (hQmem u huG h))
      have hnuδ : ¬ IsSquare ((u : F) * δ) := fun h =>
        huA (Or.inr (hQmem (u * δ) (G.mul_mem huG hδ) (by simpa using h)))
      obtain ⟨v, hvST, hvδ, hvu⟩ := _root_.GlobalTheory.QNorm.exists_place_isSquare_and_not_isSquare F δ u (S ∪ T)
        δ.ne_zero u.ne_zero hsq hnu hnuδ
      have hvS : v ∉ S := fun h => hvST (Finset.mem_union_left _ h)
      have hvT : v ∉ T := fun h => hvST (Finset.mem_union_right _ h)
      refine ⟨insert v T, Finset.disjoint_insert_right.2 ⟨hvS, hST⟩, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvT, hTk]
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hvδ
        · exact hTδ w hw
      · intro A
        obtain ⟨w, hwG, hw⟩ := hTpat A
        by_cases hwv : (IsSquare (algebraMap F (v.adicCompletion F) w) ↔ v ∉ A)
        · refine ⟨w, hwG, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hwv
          · exact hw x hx
        · refine ⟨w * u, G.mul_mem hwG huG, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · rw [isSquare_mul_iff_of_mem_sUnits hS hvS hwG huG, iff_false_intro hvu, iff_false]
            exact not_iff.1 hwv
          · rw [isSquare_mul_iff_of_mem_sUnits hS (hTS x hx) hwG huG]
            rw [iff_true_intro (huK' x hx), iff_true]
            exact hw x hx
  obtain ⟨T, h1, h2, h3, h4⟩ := key (n - 1) (by omega)
  exact ⟨T, h1, by omega, h3, h4⟩
end _root_.GlobalTheory.QNorm
end GlobalTheory.QNorm
