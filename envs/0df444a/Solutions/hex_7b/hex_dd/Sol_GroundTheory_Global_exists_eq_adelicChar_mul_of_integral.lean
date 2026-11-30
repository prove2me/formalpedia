-- Prove2me | solution 1 for GroundTheory.Global.exists_eq_adelicChar_mul_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:38.966151+00:00
-- url     : https://prove2.me/submissions/784a705a-4452-4257-a22f-a589f88f6646

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_96.hex_c2.Thm_GroundTheory_Global_mixedToInfinite_homeomorphMixedSpace
import Theorems.hex_61.hex_69.Thm_GroundTheory_Global_continuous_mixedToInfinite
import Theorems.hex_9e.hex_3d.Thm_GroundTheory_Global_mixedToInfinite_mixedEmbedding
import Theorems.hex_03.hex_db.Thm_GroundTheory_Global_mixedTrace_homeomorphMixedSpace
import Theorems.hex_06.hex_a5.Thm_GroundTheory_Global_exists_mixedSpace_char_eq
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_a1.hex_c6.Thm_GroundTheory_Global_continuous_infiniteAdeleInl
import Theorems.hex_53.hex_2a.Thm_GroundTheory_Global_algebraMap_mul_infiniteAdeleInl
import Theorems.hex_9a.hex_76.Thm_GroundTheory_Global_algebraMap_mul_finiteAdeleInr
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_be.hex_4b.Thm_GroundTheory_Global_adelicChar_algebraMap
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_63.hex_73.Thm_GroundTheory_Global_algebraMap_integers_mem_integralFiniteAdeles
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply
import Theorems.hex_48.hex_6c.Thm_GroundTheory_Global_infiniteAdeleInl_add_finiteAdeleInr
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles
import Theorems.hex_66.hex_a7.Thm_GroundTheory_Global_mul_mem_localInvDifferent
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (χ : AddChar 𝔸[K] Circle) (hχ : Continuous χ)
    (hK : ∀ k : K, χ (algebraMap K 𝔸[K] k) = 1)
    (hO : ∀ y ∈ integralFiniteAdeles (𝓞 K) K, χ (finiteAdeleInr y) = 1) :
    ∃ ξ : K, ∀ x : 𝔸[K], χ x = adelicChar K (algebraMap K 𝔸[K] ξ * x) := by
  let χM : AddChar (mixedSpace K) Circle :=
    χ.compAddMonoidHom (infiniteAdeleInl.comp (mixedToInfinite K))
  have hχM : Continuous χM :=
    hχ.comp (continuous_infiniteAdeleInl.comp continuous_mixedToInfinite)
  have hO' : ∀ a : 𝓞 K,
      χ (infiniteAdeleInl (algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K a))) = 1 := by
    intro a
    have hsplit := infiniteAdeleInl_add_finiteAdeleInr (algebraMap K 𝔸[K] (algebraMap (𝓞 K) K a))
    rw [adeleRing_algebraMap_fst, adeleRing_algebraMap_snd] at hsplit
    have h := congrArg χ hsplit
    rw [AddChar.map_add_eq_mul, hK, hO _ (algebraMap_integers_mem_integralFiniteAdeles K a),
      mul_one] at h
    exact h
  have h1 : ∀ a : 𝓞 K, χM (mixedEmbedding K (algebraMap (𝓞 K) K a)) = 1 := fun a => by
    show χ (infiniteAdeleInl (mixedToInfinite K (mixedEmbedding K _))) = 1
    rw [mixedToInfinite_mixedEmbedding]
    exact hO' a
  obtain ⟨ξ, hξO, hξ⟩ := exists_mixedSpace_char_eq χM hχM h1
  refine ⟨ξ, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_sub_mem_integralFiniteAdeles (R := 𝓞 K) x.2
  have hx : x = algebraMap K 𝔸[K] k + infiniteAdeleInl (x.1 - algebraMap K _ k) +
      finiteAdeleInr (x.2 - algebraMap K _ k) := by
    conv_lhs => rw [← infiniteAdeleInl_add_finiteAdeleInr x]
    refine Prod.ext (α := InfiniteAdeleRing K) (β := FiniteAdeleRing (𝓞 K) K) ?_ ?_
    · simp only [adeleRing_add_fst, infiniteAdeleInl_fst, finiteAdeleInr_fst,
        adeleRing_algebraMap_fst]
      abel
    · simp only [adeleRing_add_snd, infiniteAdeleInl_snd, finiteAdeleInr_snd,
        adeleRing_algebraMap_snd]
      abel
  have hinf : ∀ z, χ (infiniteAdeleInl z) =
      adelicChar K (infiniteAdeleInl (algebraMap K (InfiniteAdeleRing K) ξ * z)) := by
    intro z
    have h := hξ (homeomorphMixedSpace K z)
    have e1 : χM (homeomorphMixedSpace K z) = χ (infiniteAdeleInl z) := by
      show χ (infiniteAdeleInl (mixedToInfinite K _)) = _
      rw [mixedToInfinite_homeomorphMixedSpace]
    rw [e1] at h
    rw [h, adelicChar_of_mem_invDifferentAdeles (mem_invDifferentAdeles.mpr
      (by rw [infiniteAdeleInl_snd]; exact zero_mem _)), infiniteAdeleInl_fst,
      ← mixedTrace_homeomorphMixedSpace]
    congr 3
    rw [homeomorphMixedSpace_apply, homeomorphMixedSpace_apply, map_mul,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hfin : ∀ y ∈ integralFiniteAdeles (𝓞 K) K,
      adelicChar K (finiteAdeleInr (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * y)) = 1 := by
    intro y hy
    have hξv : ∀ v : HeightOneSpectrum (𝓞 K), (ξ : v.adicCompletion K) ∈ localInvDifferent v :=
      (forall_coe_mem_localInvDifferent_iff ξ).mpr hξO
    rw [adelicChar_of_mem_invDifferentAdeles (mem_invDifferentAdeles.mpr ?_)]
    · simp
    · intro v
      show (ξ : v.adicCompletion K) * y v ∈ localInvDifferent v
      rw [mul_comm]
      exact mul_mem_localInvDifferent (hy v) (hξv v)
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hK, hO _ hk,
    ← (algebraMap K 𝔸[K]).map_mul, adelicChar_algebraMap, algebraMap_mul_infiniteAdeleInl,
    algebraMap_mul_finiteAdeleInr, hfin _ hk, hinf]
end GroundTheory.Global
