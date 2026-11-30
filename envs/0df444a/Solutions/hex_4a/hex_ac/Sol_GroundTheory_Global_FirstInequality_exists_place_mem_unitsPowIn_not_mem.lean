-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.exists_place_mem_unitsPowIn_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:41.464709+00:00
-- url     : https://prove2.me/submissions/87a375a4-1a8b-4660-9481-f475ea6e97f3

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Theorems.hex_ad.hex_28.Thm_GroundTheory_Global_KummerIndex_radicalGroup_le
import Theorems.hex_07.hex_45.Thm_GroundTheory_Global_KummerIndex_finrank_kummerExtension_radicalGroup
import Theorems.hex_c6.hex_b6.Thm_GroundTheory_Global_KummerIndex_isCyclic_kummerExtension_radicalGroup
import Theorems.hex_78.hex_0b.Thm_GroundTheory_Global_KummerIndex_unitsPowIn_kummerExtension_radicalGroup
import Theorems.hex_59.hex_4a.Thm_GroundTheory_Global_KummerIndex_exists_pow_eq_kummerExtension_radicalGroup
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_0a.hex_8c.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_eventually_splitsCompletely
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
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3c.hex_22.Thm_GroundTheory_Global_InfinitePlace_splitsCompletely_kummerExtension_iff
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_3e.hex_d7.Thm_GroundTheory_Global_KummerIndex_exists_mul_zpow_inv_mem_unitsPow
import Theorems.hex_38.hex_75.Thm_GroundTheory_Global_KummerIndex_hasEnoughRootsOfUnity_of_ringHom
import Theorems.hex_48.hex_ac.Thm_GroundTheory_Global_KummerIndex_units_map_mem_localUnits
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_ea.hex_98.Thm_GroundTheory_Global_splitsCompletely_kummerExtension_iff
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_f3.hex_98.Thm_GroundTheory_ProfCoh_unitsPow_le_unitsPowIn
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
open GroundTheory.Global.KummerIndex
open SemiLocal
universe u
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]
namespace GroundTheory.Global.KummerIndex
namespace _root_.GroundTheory.Global.FirstInequality
theorem _root_.solution
    (hFI : FirstInequality.{u}) {a x : Kˣ} (hx : x ∉ radicalGroup K p a)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hpS : ∀ v, (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (haS : ∀ v ∉ S, v.valuation K (a : K) = 1) (hxS : ∀ v ∉ S, v.valuation K (x : K) = 1) :
    ∃ v ∉ S, a ∈ unitsPowIn K p (v.adicCompletion K) ∧
      x ∉ unitsPowIn K p (v.adicCompletion K) := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  let Ω := AlgebraicClosure K
  let L := kummerExtension K p Ω (radicalGroup K p a)
  have hL : unitsPowIn K p L = radicalGroup K p a :=
    unitsPowIn_kummerExtension_radicalGroup Ω a
  obtain ⟨α, hα⟩ := exists_pow_eq_kummerExtension_radicalGroup (p := p) Ω a
  have : HasEnoughRootsOfUnity L p := hasEnoughRootsOfUnity_of_ringHom (algebraMap K L) p
  let xL : Lˣ := Units.map (algebraMap K L : K →* L) x
  have hxL : xL ∉ unitsPow L p := by
    intro h
    apply hx
    rw [← hL]
    exact Subgroup.mem_comap.2 h
  let L' := kummerExtension L p (AlgebraicClosure L) (radicalGroup L p xL)
  have hfin : finrank L L' = p := finrank_kummerExtension_radicalGroup _ hxL
  have : IsCyclic Gal(L'/L) := isCyclic_kummerExtension_radicalGroup _ hxL
  suffices h : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite, SplitsCompletely L' w by
    have h1 := hFI.finrank_eq_one_of_eventually_splitsCompletely h
    rw [hfin] at h1
    exact (Fact.out : p.Prime).one_lt.ne' h1
  have hev : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite, below K w ∉ S :=
    tendsto_below.eventually hS.eventually_cofinite_notMem
  filter_upwards [hev] with w hw
  rw [splitsCompletely_kummerExtension_iff]
  suffices key : xL ∈ unitsPowIn L p (w.adicCompletion L) by
    intro c hc
    exact mem_unitsPowIn.1 (radicalGroup_le key (unitsPow_le_unitsPowIn L p _) hc)
  set v := below K w
  have hpv : (p : 𝓞 K) ∉ v.asIdeal := fun h ↦ hw (hpS v h)
  let ιK : Kˣ →* (w.adicCompletion L)ˣ := Units.map (algebraMap K (w.adicCompletion L) : K →* _)
  let ιv : (v.adicCompletion K)ˣ →* (w.adicCompletion L)ˣ :=
    Units.map (algebraMap (v.adicCompletion K) (w.adicCompletion L) : _ →* _)
  let κ : Kˣ →* (v.adicCompletion K)ˣ := Units.map (algebraMap K (v.adicCompletion K) : K →* _)
  have hικ (z : Kˣ) : ιv (κ z) = ιK z := by
    apply Units.ext
    simp only [ιv, ιK, κ, Units.coe_map, MonoidHom.coe_coe]
    exact (IsScalarTower.algebraMap_apply K (v.adicCompletion K) (w.adicCompletion L) _).symm
  have hxLw : ((ιK x : (w.adicCompletion L)ˣ) : w.adicCompletion L) =
      algebraMap L (w.adicCompletion L) (xL : L) := by
    simp only [ιK, xL, Units.coe_map, MonoidHom.coe_coe]
    exact IsScalarTower.algebraMap_apply K L (w.adicCompletion L) _
  suffices h : ιK x ∈ unitsPow (w.adicCompletion L) p by
    obtain ⟨b, hb⟩ := mem_unitsPow.1 h
    refine mem_unitsPowIn.2 ⟨b, ?_⟩
    rw [← hxLw, ← hb, Units.val_pow_eq_pow_val]
  by_cases ha : a ∈ unitsPowIn K p (v.adicCompletion K)
  · obtain ⟨b, hb⟩ := mem_unitsPow.1 (Subgroup.mem_comap.1 (hcon v hw ha))
    refine mem_unitsPow.2 ⟨ιv b, ?_⟩
    rw [← map_pow, hb]
    exact hικ x
  · have ha' : κ a ∉ unitsPow (v.adicCompletion K) p := fun h ↦ ha (Subgroup.mem_comap.2 h)
    obtain ⟨k, hk⟩ := exists_mul_zpow_inv_mem_unitsPow v p hpv
      (units_map_mem_localUnits v (haS v hw)) (units_map_mem_localUnits v (hxS v hw)) ha'
    obtain ⟨b, hb⟩ := mem_unitsPow.1 hk
    have hα0 : algebraMap L (w.adicCompletion L) (α : L) ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      intro h0
      have h1 : (α : kummerExtension K p Ω (radicalGroup K p a)) = 0 := h0
      rw [h1, zero_pow (Fact.out : p.Prime).ne_zero, eq_comm, map_eq_zero] at hα
      exact a.ne_zero hα
    let αw : (w.adicCompletion L)ˣ := Units.mk0 _ hα0
    have hαw : αw ^ p = ιK a := by
      apply Units.ext
      simp only [αw, ιK, Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_coe]
      rw [← map_pow]
      change algebraMap L (w.adicCompletion L) ((α ^ p : kummerExtension K p Ω _) : L) = _
      rw [hα, IsScalarTower.algebraMap_apply K L (w.adicCompletion L)]
    refine mem_unitsPow.2 ⟨ιv b * αw ^ k, ?_⟩
    have hb' : ιv b ^ p = ιK x * (ιK a ^ k)⁻¹ := by
      rw [← map_pow, hb, map_mul, map_inv, map_zpow, hικ, hικ]
    have hαk : (αw ^ k) ^ p = ιK a ^ k := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hαw]
    rw [mul_pow, hb', hαk, inv_mul_cancel_right]
end _root_.GroundTheory.Global.FirstInequality
end GroundTheory.Global.KummerIndex
