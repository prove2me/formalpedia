-- Prove2me | solution 1 for GlobalTheory.EtC.sch_cls_cocycle_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:30:02.556741+00:00
-- url     : https://prove2.me/submissions/c41d3aa7-838c-4839-9d79-a07d78ff2af3

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
import Theorems.hex_1a.hex_ea.Thm_GlobalTheory_EtC_SchCls_res_comp
import Theorems.hex_a1.hex_68.Thm_P2M_GlobalTheory_EtC_SchCls_map_id__0a1f357b0bf3
import Theorems.hex_1c.hex_bf.Thm_GlobalTheory_EtC_SchCls_map_units_smul
import Theorems.hex_74.hex_8a.Thm_GlobalTheory_EtC_SchCls_res_units_smul
import Theorems.hex_a9.hex_75.Thm_P2M_GlobalTheory_EtC_SchCls_ev___sch_a6dc86ccf595
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_EtC_CupSpec_ev_zero
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.SchCls
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (I : Cx R) (m n k : ℤ), m + 1 = n → n + 1 = k → (∀ z : Sec (I.X n) X, Sec.map (I.d n k) z = 0 → ∃ α : Cocycle ((chains R).obj (sch.obj X)) I n, (∀ (U : Scheme.{0}) (x : U ⟶ X), ev α.1 0 n (by simp) U x = Sec.res x z) ∧ ∀ (p : ℕ) s h U x, ev α.1 (p + 1) s h U x = 0) ∧ ∀ α : Cocycle ((chains R).obj (sch.obj X)) I n, Sec.map (I.d n k) (ev α.1 0 n (by simp) X (𝟙 X)) = 0 ∧ (CohomologyClass.mk α = 0 ↔ ∃ y : Sec (I.X m) X, Sec.map (I.d m n) y = ev α.1 0 n (by simp) X (𝟙 X)) := by
  intro R _ X I m n k hmn hnk
  refine ⟨fun z hz => ?_, fun α => ?_⟩
  · obtain ⟨a, ha⟩ := CupSpec.ev_exists (R := R) (E := sch.obj X) (I := I) (n := n)
      (fun p s h U x => if hp : p = 0 then
        Sec.map (I.XIsoOfEq (show n = s by omega)).hom (Sec.res (x : U ⟶ X) z) else 0)
      (by
        intro p s h V U g x
        by_cases hp : p = 0
        · subst hp
          simp only [dif_pos]
          erw [CupSpec.map_res, res_comp]
          rfl
        · simp only [dif_neg hp]
          exact map_zero _)
    have hc : δ n k a = 0 := by
      refine CupSpec.ev_ext _ _ fun p t ht U x => ?_
      erw [CupSpec.ev_zero]
      cases p with
      | zero =>
        have hkt : k = t := by omega
        subst hkt
        erw [CupSpec.ev_δ_zero hnk a U n k (by simp) ht x, ha]
        simp only [dif_pos, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, map_id']
        erw [← CupSpec.map_res, hz]
        exact map_zero _
      | succ p =>
        erw [ev_δ_sch hnk a U p (-((p + 1 : ℕ) : ℤ) + n) t (by omega) ht x, ha, ha]
        simp only [Nat.add_one_ne_zero, dif_neg, not_false_eq_true, map_zero, zero_add]
        split_ifs with he hp0
        · rfl
        · exact absurd (hp0 ▸ (⟨0, rfl⟩ : Even 0)) he
        · exact smul_zero _
    refine ⟨Cocycle.mk a k hnk hc, fun U x => ?_, fun p s h U x => ?_⟩
    · change ev a 0 n _ U x = _
      erw [ha]
      simp only [dif_pos, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, map_id']
    · change ev a (p + 1) s h U x = 0
      erw [ha]
      simp
  · have hδ := Cocycle.δ_eq_zero α k
    refine ⟨?_, ?_⟩
    · have h0 := CupSpec.ev_δ_zero hnk α.1 X n k (by simp) (by simp) (𝟙 X)
      erw [hδ, CupSpec.ev_zero] at h0
      exact h0.symm
    erw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff α m hmn]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨ev β 0 m (by simp) X (𝟙 X), ?_⟩
      erw [← hβ, CupSpec.ev_δ_zero hmn β X m n (by simp) (by simp)]
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := CupSpec.ev_exists (R := R) (E := sch.obj X) (I := I) (n := m)
        (fun p s h U x => if hp : p = 0 then
          Sec.map (I.XIsoOfEq (show m = s by omega)).hom (Sec.res (x : U ⟶ X) y)
          else if Even p then 0 else (-k.negOnePow) • ev α.1 (p + 1) s (by omega) U x)
        (by
          intro p s h V U g x
          by_cases hp : p = 0
          · subst hp
            simp only [dif_pos]
            erw [CupSpec.map_res, res_comp]
            rfl
          · simp only [dif_neg hp]
            split_ifs
            · exact map_zero _
            · erw [res_units_smul, CupSpec.ev_res]
              rfl)
      refine ⟨b, CupSpec.ev_ext _ _ fun p t ht U x => ?_⟩
      cases p with
      | zero =>
        have hnt : n = t := by omega
        subst hnt
        erw [CupSpec.ev_δ_zero hmn b U m n (by simp) ht x, hb]
        simp only [dif_pos, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, map_id']
        erw [← CupSpec.map_res, hy, CupSpec.ev_res]
        congr 1
      | succ p =>
        erw [ev_δ_sch hmn b U p (-((p + 1 : ℕ) : ℤ) + m) t (by omega) ht x, hb, hb]
        have hc := ev_δ_sch hnk α.1 U (p + 1) (-((p + 1 : ℕ) : ℤ) + m) t (by omega) (by omega) x
        erw [hδ, CupSpec.ev_zero] at hc
        rcases Nat.even_or_odd p with he | ho
        · have hne : ¬ Even (p + 1) := Nat.not_even_iff_odd.mpr he.add_one
          simp only [Nat.add_one_ne_zero, dif_neg, not_false_eq_true, hne, if_false, if_pos he,
            add_zero] at hc ⊢
          erw [map_units_smul, eq_neg_of_add_eq_zero_left hc.symm, smul_neg, smul_smul]
          simp [Int.units_mul_self]
        · have hne : ¬ Even p := Nat.not_even_iff_odd.mpr ho
          have hp0 : p ≠ 0 := fun h => hne (h ▸ (⟨0, rfl⟩ : Even 0))
          have hev : Even (p + 1) := ho.add_one
          simp only [Nat.add_one_ne_zero, dif_neg, not_false_eq_true, hev, if_true, hne, if_false,
            dif_neg hp0, map_zero, zero_add]
          have hkn : k.negOnePow = -n.negOnePow := by rw [← hnk, Int.negOnePow_succ]
          erw [hkn, neg_neg, smul_smul, Int.units_mul_self, one_smul]
end GlobalTheory.EtC
