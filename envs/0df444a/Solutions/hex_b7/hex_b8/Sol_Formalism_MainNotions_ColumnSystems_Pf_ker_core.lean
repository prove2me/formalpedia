-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ker_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:32:39.37449+00:00
-- url     : https://prove2.me/submissions/2d1abb8b-228c-423f-b02e-0206d71172c7

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_9d.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_bad_zero
import Theorems.hex_91.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_bad_mul
import Theorems.hex_e2.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_bad_sum
import Theorems.hex_3a.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_prim_div
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p : ℕ} {w : O} (hw : Irreducible w) {V : Type} [AddCommGroup V] [Module O V]
    (form : V → V → KK O) (L L₁ : Submodule O V) {n : ℕ} (al be : Fin n → V) (hli : LinearIndependent O al)
    (hA : Submodule.span O (Set.range al) = L) (hB : Submodule.span O (Set.range be) = L)
    (hbil : ∀ a η : Fin n → O, form (∑ i, a i • al i) (∑ i, η i • be i) =
      ∑ i, algebraMap O (KK O) (a i * η i) * form (al i) (be i))
    {D : ℝ} (hG : GoodSub p form L L₁ D) (a : Fin n → O) (ha : (∑ i, a i • al i) ∈ L₁)
    (h0 : ∀ i, vLE p (form (al i) (be i)) D → a i = 0) : a = 0 := by
  by_contra hne
  obtain ⟨k, a', ha', i0, hu⟩ := prim_div hw a hne
  have hwk : w ^ k ≠ 0 := pow_ne_zero _ hw.ne_zero
  have hL : (∑ i, a' i • al i) ∈ L := by
    rw [← hA]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsm : w ^ k • (∑ i, a' i • al i) = ∑ i, a i • al i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← ha']
  have h1 : (∑ i, a' i • al i) ∈ L₁ := hG.1.2 _ _ hwk hL (by rw [hsm]; exact ha)
  have hprim : PrimIn L₁ (∑ i, a' i • al i) := by
    refine ⟨h1, fun c x hx hcx => ?_⟩
    have hxL : x ∈ Submodule.span O (Set.range al) := by rw [hA]; exact hG.1.1 hx
    obtain ⟨ξ, hξ⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hxL
    have hz : ∑ i, (a' i - c * ξ i) • al i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, hξ, ← hcx, sub_self]
    have := Fintype.linearIndependent_iff.1 hli _ hz i0
    have h2 : a' i0 = c * ξ i0 := sub_eq_zero.1 this
    rw [h2] at hu
    exact isUnit_of_mul_isUnit_left hu
  obtain ⟨y, hyL, hy⟩ := hG.2 _ hprim
  have hyS : y ∈ Submodule.span O (Set.range be) := by rw [hB]; exact hyL
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hyS
  rw [← hη, hbil] at hy
  refine bad_sum _ _ (fun i _ => ?_) hy
  by_cases hi : vLE p (form (al i) (be i)) D
  · have : a' i = 0 := by
      have h3 := h0 i hi
      rw [ha'] at h3
      exact (mul_eq_zero.1 h3).resolve_left hwk
    rw [this, zero_mul, map_zero, zero_mul]
    exact bad_zero p D
  · exact bad_mul _ hi
end Formalism.MainNotions.ColumnSystems.Pf
