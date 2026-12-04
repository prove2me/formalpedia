-- Prove2me | solution 1 for GroundTheory.Global.Artin.artinLocalLog_indFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:13.670008+00:00
-- url     : https://prove2.me/submissions/cda50c86-baab-4ec3-a652-00dd87e3d1d1

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Theorems.hex_50.hex_35.Thm_GroundTheory_Global_Artin_cosetAverage_pow_eq_cosetAvg
import Theorems.hex_fa.hex_1b.Thm_GroundTheory_Global_Artin_fixedFieldFun_apply
import Theorems.hex_69.hex_15.Thm_GroundTheory_Global_Artin_localAverage_subfieldPlace
import Theorems.hex_a6.hex_80.Thm_GroundTheory_Global_Artin_frobIndex_pos
import Theorems.hex_04.hex_19.Thm_GroundTheory_Global_Artin_natCast_pow_cpow_neg
import Theorems.hex_5f.hex_5b.Thm_GroundTheory_Global_Artin_absNorm_subfieldPlace
import Theorems.hex_43.hex_be.Thm_GroundTheory_Global_Artin_cosetAvg_indFun
import Theorems.hex_ff.hex_06.Thm_GroundTheory_Global_Artin_exists_frobElem_isArithFrobAt
import Theorems.hex_8f.hex_5a.Thm_GroundTheory_Global_Artin_extendByZero_coe
import Theorems.hex_b0.hex_0d.Thm_GroundTheory_Global_Artin_fixedFieldMulEquiv_apply
import Theorems.hex_7a.hex_2d.Thm_GroundTheory_Global_Artin_subfieldInfinitePlaceEquiv_mk
import Theorems.hex_e4.hex_b9.Thm_GroundTheory_Global_Artin_subfieldPlaceEquiv_mk
import Theorems.hex_c8.hex_bd.Thm_GroundTheory_Global_Artin_zpowers_arithFrob_eq_top
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_11.hex_68.Thm_GroundTheory_Global_hasSum_artinLocalLog
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_64.hex_42.Thm_GroundTheory_GroupCoh_doubleCosetMap_mk
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.Artin.extendByZero_coe
attribute [local simp] GroundTheory.Global.Artin.fixedFieldMulEquiv_apply
attribute [local simp] GroundTheory.Global.Artin.subfieldInfinitePlaceEquiv_mk
attribute [local simp] GroundTheory.Global.Artin.subfieldPlaceEquiv_mk
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.GroupCoh.doubleCosetMap_mk
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf


attribute [local simp] GroundTheory.Global.Artin.fixedFieldFun_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
open Classical
namespace GroundTheory.Global.Artin
theorem _root_.solution [Fintype Gal(L/K)] [Fintype H] {f : H → ℂ} (hf : IsClassFun f)
    {s : ℂ} (hs : 1 < s.re) (v : HeightOneSpectrum (𝓞 K)) :
    artinLocalLog K L (indFun H.subtype f) s v =
      ∑ q : DoubleCoset.Quotient (H : Set Gal(L/K))
          (MulAction.stabilizer Gal(L/K) (placeAbove (L := L) v).asIdeal),
        artinLocalLog (fixedField H) L (fixedFieldFun H f) s
          (subfieldPlace H (placeAbove (L := L) v) q.out) := by
  set w := placeAbove (L := L) v with hw
  set D := MulAction.stabilizer Gal(L/K) w.asIdeal with hD
  set I := w.asIdeal.inertia Gal(L/K) with hI
  set φ := arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal with hφdef
  have hφ : IsArithFrobAt (𝓞 K) φ w.asIdeal := IsArithFrobAt.arithFrobAt _ _ _
  have hID : I ≤ D := Ideal.inertia_le_stabilizer w.asIdeal
  have hgen := zpowers_arithFrob_eq_top w hφ
  set r : DoubleCoset.Quotient (H : Set Gal(L/K)) D → ℕ := fun q ↦ frobIndex H D I q.out with hr
  have hr0 : ∀ q, 0 < r q := fun q ↦ frobIndex_pos hID q.out
  set φx : DoubleCoset.Quotient (H : Set Gal(L/K)) D → H :=
    fun q ↦ (exists_frobElem_isArithFrobAt H w hφ q.out).choose with hφx
  have hφx1 := fun q : DoubleCoset.Quotient (H : Set Gal(L/K)) D ↦ (exists_frobElem_isArithFrobAt H w hφ (Quotient.out q)).choose_spec.1
  have hφx2 := fun q : DoubleCoset.Quotient (H : Set Gal(L/K)) D ↦ (exists_frobElem_isArithFrobAt H w hφ (Quotient.out q)).choose_spec.2
  set u : DoubleCoset.Quotient (H : Set Gal(L/K)) D → HeightOneSpectrum (𝓞 (fixedField H)) :=
    fun q ↦ subfieldPlace H w q.out with hu
  set f' := fixedFieldFun H f

  set T : DoubleCoset.Quotient (H : Set Gal(L/K)) D → ℕ → ℂ := fun q m ↦
    if r q ∣ m then artinTerm (fixedField H) L f' s (u q) (m / r q) else 0 with hT
  have hkey : ∀ (R k : ℕ) (A X : ℂ), 0 < R →
      (R : ℂ) * A * X ^ (R * k) / ((R * k : ℕ) : ℂ) = A * X ^ (R * k) / k := by
    intro R k A X hR
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      push_cast
      field_simp
  have hA : ∀ m : ℕ, artinTerm K L (indFun H.subtype f) s v m = ∑ q, T q m := by
    intro m
    have hloc : localAverage L v (indFun H.subtype f) m =
        cosetAvg I φ (indFun H.subtype f) (m : ℤ) := cosetAverage_pow_eq_cosetAvg _ _ _ _
    rw [artinTerm, hloc, cosetAvg_indFun hID hφ.mem_stabilizer hgen hf (fun q ↦ q.out)
      (DoubleCoset.out_eq' _ _) φx hφx1 (m : ℤ), Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change _ = if r q ∣ m then artinTerm (fixedField H) L f' s (u q) (m / r q) else 0
    have hdvd : ((r q : ℕ) : ℤ) ∣ (m : ℤ) ↔ r q ∣ m := Int.natCast_dvd_natCast
    simp only [hr] at hdvd
    split_ifs with h1 h2 h2
    · obtain ⟨k, rfl⟩ := h2
      have hk : (((r q * k : ℕ) : ℤ) / (r q : ℤ)) = k := by
        push_cast
        exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (hr0 q).ne')
      simp only [hr] at hk ⊢
      rw [hk, Nat.mul_div_cancel_left _ (hr0 q), artinTerm,
        localAverage_subfieldPlace H hf w _ _ (hφx2 q), absNorm_subfieldPlace H v w,
        natCast_pow_cpow_neg, ← pow_mul]
      exact hkey _ k _ _ (hr0 q)
    · exact absurd (hdvd.1 h1) h2
    · exact absurd (hdvd.2 h2) h1
    · simp

  have hinj : ∀ q, Function.Injective fun k : ℕ ↦ r q * k := fun q ↦
    fun a b h ↦ Nat.eq_of_mul_eq_mul_left (hr0 q) h
  have hcomp : ∀ q, (T q ∘ fun k : ℕ ↦ r q * k) = fun k ↦ artinTerm (fixedField H) L f' s (u q) k :=
    fun q ↦ funext fun k ↦ by
      simp only [hT, Function.comp_apply, dvd_mul_right, if_true,
        Nat.mul_div_cancel_left _ (hr0 q)]
  have hsupp : ∀ q, Function.support (T q) ⊆ Set.range fun k : ℕ ↦ r q * k := by
    intro q m hm
    by_contra hnot
    apply hm
    simp only [hT]
    rw [if_neg]
    rintro ⟨k, rfl⟩
    exact hnot ⟨k, rfl⟩
  have hsum : ∀ q, Summable (T q) := fun q ↦
    ((hinj q).summable_iff fun m hm ↦ Function.notMem_support.1 fun h ↦ hm (hsupp q h)).1
      (by rw [hcomp q]; exact (hasSum_artinLocalLog f' hs (u q)).summable)
  have htsum : ∀ q, ∑' m, T q m = artinLocalLog (fixedField H) L f' s (u q) := fun q ↦ by
    rw [← (hinj q).tsum_eq (hsupp q)]
    exact congrArg tsum (hcomp q)
  rw [artinLocalLog, tsum_congr hA, Summable.tsum_finsetSum fun q _ ↦ hsum q]
  exact Finset.sum_congr rfl fun q _ ↦ htsum q
end GroundTheory.Global.Artin
