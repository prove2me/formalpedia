-- Prove2me | solution 1 for UpperTheory.V.FW.hMinus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:26:38.071775+00:00
-- url     : https://prove2.me/submissions/fbcbd36c-994e-4605-b102-5f1f87a5949c

import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Definitions.hex_cd.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_RealGen
import Definitions.hex_7a.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_Mk0PrincipalEqOne
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_HMinus
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_55.hex_21.Thm_UpperTheory_V_FW_hasse
import Theorems.hex_40.hex_30.Thm_UpperTheory_V_FW_realGen
import Theorems.hex_5a.hex_52.Thm_UpperTheory_V_Kum_class_map_mk0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors
section
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {ι : Type}
private theorem hMinus_im (φ : K →+* ℂ) {a : K} (ha : cE K a = a) : (φ a).im = 0 := by
  have h := IsCMField.complexEmbedding_complexConj K φ a
  have h2 : IsCMField.complexConj K a = a := ha
  rw [h2] at h
  exact Complex.conj_eq_iff_im.1 h.symm
private theorem hMinus_re (φ : K →+* ℂ) {a : K} (ha : cE K a = a) (h0 : a ≠ 0) : (φ a).re ≠ 0 := by
  intro hre
  apply h0
  have h : φ a = 0 := Complex.ext hre (hMinus_im φ ha)
  exact φ.injective (by rw [h, map_zero])
private theorem hMinus_mul (e : ι → K →+* ℂ) {a b : K} (ha : cE K a = a) (ha0 : a ≠ 0) (hb : cE K b = b) (hb0 : b ≠ 0) :
    sgn e (a * b) = sgn e a + sgn e b := by
  funext i
  simp only [sgn, Pi.add_apply, map_mul, Complex.mul_re, hMinus_im (e i) ha, hMinus_im (e i) hb,
    mul_zero, sub_zero]
  have h1 := hMinus_re (e i) ha ha0
  have h2 := hMinus_re (e i) hb hb0
  rcases h1.lt_or_gt with p | p <;> rcases h2.lt_or_gt with q | q
  · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg p q).le), if_pos p, if_pos q]
    decide
  · rw [if_pos (mul_neg_of_neg_of_pos p q), if_pos p, if_neg (not_lt.mpr q.le)]
    decide
  · rw [if_pos (mul_neg_of_pos_of_neg p q), if_neg (not_lt.mpr p.le), if_pos q]
    decide
  · rw [if_neg (not_lt.mpr (mul_pos p q).le), if_neg (not_lt.mpr p.le), if_neg (not_lt.mpr q.le)]
    decide
private theorem hMinus_neg (f : ι → ZMod 2) : -f = f := by
  funext i
  exact ZMod.neg_eq_self_mod_two _
private theorem hMinus_ne (u : (𝓞 K)ˣ) : ((u : 𝓞 K) : K) ≠ 0 := by
  intro h
  apply u.ne_zero
  exact RingOfIntegers.ext (h.trans (by simp))
private theorem hMinus_unit (e : ι → K →+* ℂ) {f : ι → ZMod 2} (hf : f ∈ sgnE e) :
    ∃ u : (𝓞 K)ˣ, cE K ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) ∧ f = sgn e ((u : 𝓞 K) : K) := by
  unfold sgnE at hf
  induction hf using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨1, by simp, ?_⟩
    funext i
    simp [sgn]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u * v, ?_, ?_⟩
    · push_cast
      rw [map_mul, hu, hv]
    · push_cast
      rw [hMinus_mul e hu (hMinus_ne u) hv (hMinus_ne v)]
  | neg x _ hx =>
    rwa [hMinus_neg]
private theorem hMinus_pos (e : ι → K →+* ℂ) (he : Function.Surjective e) {a : K} (ha : cE K a = a) (h0 : a ≠ 0)
    (h : sgn e a = 0) (φ : K →+* ℂ) : 0 < (φ a).re := by
  obtain ⟨i, rfl⟩ := he φ
  have hi := congr_fun h i
  simp only [sgn, Pi.zero_apply] at hi
  split_ifs at hi with hlt
  · exact absurd hi (by decide)
  · exact lt_of_le_of_ne (not_lt.mp hlt) (hMinus_re (e i) ha h0).symm
end
private theorem idMap_complexConj_involutive {K : Type} [Field K] [NumberField K] [IsCMField K] (I : ↥(Ideal (𝓞 K))⁰) :
    idMap (cE K) (idMap (cE K) I) = I := by
  apply Subtype.ext
  show Ideal.map (RingOfIntegers.mapRingEquiv (cE K))
    (Ideal.map (RingOfIntegers.mapRingEquiv (cE K)) (I : Ideal (𝓞 K))) = I
  have hs : (RingOfIntegers.mapRingEquiv (cE K)).symm = RingOfIntegers.mapRingEquiv (cE K) := by
    ext x
    simp only [cE, RingOfIntegers.mapRingEquiv_symm_apply, RingOfIntegers.mapRingEquiv_apply]
    simp
    rw [AlgEquiv.symm_apply_eq, IsCMField.complexConj_apply_apply]
  have h := Ideal.map_of_equiv (I := (I : Ideal (𝓞 K))) (RingOfIntegers.mapRingEquiv (cE K))
  rw [hs] at h
  exact h
private theorem classGroup_inv_mul_mem_difR_of_sign {K : Type} [Field K] [NumberField K] [IsCMField K] {ι : Type} (e : ι → K →+* ℂ)
    (hU : UnrFin K) (he : Function.Surjective e) (I J : ↥(Ideal (𝓞 K))⁰) (a b : 𝓞 K) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (har : cE K (a : K) = a) (hbr : cE K (b : K) = b)
    (hIa : ((I * idMap (cE K) I : ↥(Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = Ideal.span {a})
    (hJb : ((J * idMap (cE K) J : ↥(Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = Ideal.span {b})
    (hx : ClassGroup.mk0 I ∈ minK (clMap (cE K))) (hs : sgn e (a : K) + sgn e (b : K) ∈ sgnE e) :
    (ClassGroup.mk0 I)⁻¹ * ClassGroup.mk0 J ∈ difR (clMap (cE K)) := by
  obtain ⟨u, hu, hsu⟩ := hMinus_unit e hs
  have ha0' : (a : K) ≠ 0 := fun h => ha0 (RingOfIntegers.ext (h.trans (by simp)))
  have hb0' : (b : K) ≠ 0 := fun h => hb0 (RingOfIntegers.ext (h.trans (by simp)))
  have habr : cE K ((a : K) * b) = (a : K) * b := by rw [map_mul, har, hbr]
  have hab0 : (a : K) * b ≠ 0 := mul_ne_zero ha0' hb0'
  have hcr : cE K (((a * b * (u : 𝓞 K) : 𝓞 K)) : K) = ((a * b * (u : 𝓞 K) : 𝓞 K) : K) := by
    push_cast
    rw [map_mul, habr, hu]
  have hc0 : (((a * b * (u : 𝓞 K) : 𝓞 K)) : K) ≠ 0 := by
    push_cast
    exact mul_ne_zero hab0 (hMinus_ne u)
  have hcs : sgn e (((a * b * (u : 𝓞 K) : 𝓞 K)) : K) = 0 := by
    have e1 : (((a * b * (u : 𝓞 K) : 𝓞 K)) : K) = (a : K) * b * ((u : 𝓞 K) : K) := by push_cast; rfl
    rw [e1, hMinus_mul e habr hab0 hu (hMinus_ne u), hMinus_mul e har ha0' hbr hb0', hsu]
    calc sgn e ((u : 𝓞 K) : K) + sgn e ((u : 𝓞 K) : K)
        = -sgn e ((u : 𝓞 K) : K) + sgn e ((u : 𝓞 K) : K) := by rw [hMinus_neg]
      _ = 0 := neg_add_cancel _
  have hpos : ∀ φ : K →+* ℂ, 0 < (φ (((a * b * (u : 𝓞 K) : 𝓞 K)) : K)).re :=
    hMinus_pos e he hcr hc0 hcs
  have hL : ((idMap (cE K) I * J) * idMap (cE K) (idMap (cE K) I * J) : ↥(Ideal (𝓞 K))⁰) =
      (I * idMap (cE K) I) * (J * idMap (cE K) J) := by
    rw [map_mul, idMap_complexConj_involutive]
    ac_rfl
  have hLs : (((idMap (cE K) I * J) * idMap (cE K) (idMap (cE K) I * J) : ↥(Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.span {a * b * (u : 𝓞 K)} := by
    rw [hL, Submonoid.coe_mul, hIa, hJb, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_right_unit u.isUnit]
  have hmem := hasse K (a * b * (u : 𝓞 K)) (idMap (cE K) I * J) hU hcr hpos hLs
  have hinv : clMap (cE K) (ClassGroup.mk0 I) = (ClassGroup.mk0 I)⁻¹ := by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.id_apply] at hx
    exact eq_inv_of_mul_eq_one_left hx
  rwa [map_mul, ← class_map_mk0, hinv] at hmem
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors
namespace UpperTheory.V.FW
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (ι : Type) [Finite ι] (e : ι → K →+* ℂ) (V : AddSubgroup (ι → ZMod 2)), UnrFin K → Function.Surjective (IsCMField.unitsMulComplexConjInv K) → Function.Surjective e → (∀ a : K, cE K a = a → sgn e a ∈ V) → (difR (clMap (cE K))).relIndex (minK (clMap (cE K))) ≤ (sgnE e).relIndex V := by
  intro K _ _ _ ι _ e V hU hsurj he hV
  have hx : ∀ x : minK (clMap (cE K)), ∃ (I : ↥(Ideal (𝓞 K))⁰) (a : 𝓞 K),
      ClassGroup.mk0 I = (x : ClassGroup (𝓞 K)) ∧ a ≠ 0 ∧ cE K (a : K) = a ∧
      ((I * idMap (cE K) I : ↥(Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = Ideal.span {a} :=
    fun x => realGen K x hsurj x.2
  choose I a hI ha0 har hIa using hx
  let g : minK (clMap (cE K)) → V := fun x => ⟨sgn e (a x : K), hV _ (har x)⟩
  let F : minK (clMap (cE K)) ⧸ (difR (clMap (cE K))).subgroupOf (minK (clMap (cE K))) →
      V ⧸ (sgnE e).addSubgroupOf V := fun c => ((g c.out : V) : V ⧸ (sgnE e).addSubgroupOf V)
  have hinj : Function.Injective F := by
    intro c d hcd
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h1 := QuotientAddGroup.eq.mp hcd
    rw [AddSubgroup.mem_addSubgroupOf] at h1
    have h2 : sgn e (a c.out : K) + sgn e (a d.out : K) ∈ sgnE e := by
      have e2 : ((-g c.out + g d.out : V) : ι → ZMod 2) = -sgn e (a c.out : K) + sgn e (a d.out : K) := rfl
      rw [e2, hMinus_neg] at h1
      exact h1
    have hm : ClassGroup.mk0 (I c.out) ∈ minK (clMap (cE K)) := by
      rw [hI c.out]
      exact c.out.2
    have key := classGroup_inv_mul_mem_difR_of_sign e hU he (I c.out) (I d.out) (a c.out) (a d.out) (ha0 _) (ha0 _) (har _) (har _)
      (hIa _) (hIa _) hm h2
    rw [hI, hI] at key
    simpa using key
  show ((difR (clMap (cE K))).subgroupOf (minK (clMap (cE K)))).index ≤ ((sgnE e).addSubgroupOf V).index
  exact Nat.card_le_card_of_injective F hinj
end UpperTheory.V.FW
