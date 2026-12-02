-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.multi_diamond_of_group_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:50:27.159394+00:00
-- url     : https://prove2.me/submissions/d680fe8e-0628-4a72-a679-61a83302976f

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Theorems.hex_36.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_action_mulSingle_eq_dilation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1d.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_mul_right_of_normalises
import Theorems.hex_8c.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_multi_diamond_conj_mem
import Theorems.hex_7e.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_multi_diamond_mul
import Theorems.hex_93.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_multi_diamond_of_is_diamond
import Theorems.hex_9b.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_multi_diamond_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
    (g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) : ∃ (k : (D.mem u).A.vT → ℤ)
      (δ : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      MultiPlaceDiamond (Tf.cls 0 (Nat.zero_le _)).lev (fun v => (Tf.atT.eV v).1) (fun v => (Tf.atT.eV v).2) k δ ∧
      (∀ v, ((k v : ℤ) : (D.mem u).A.Fv v) = (((t2xU v).symm (g v) : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v)) ∧
      ∀ c, (Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _)).y (t2xAc Tf hE g c)) : Cls (Tf.cls 0 (Nat.zero_le _)).lev) =
        Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _)).y c * δ) := by
  have hplinj : Function.Injective (fun v : (D.mem u).A.vT => (Tf.atT.eV v).1) :=
    fun a b h => Tf.atT.eV.injective (Subtype.ext h)
  rw [← Finset.univ_prod_mulSingle g]
  refine Finset.prod_induction (fun i => Pi.mulSingle i (g i))
    (fun g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ => ∃ (k : (D.mem u).A.vT → ℤ)
      (δ : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      MultiPlaceDiamond (Tf.cls 0 (Nat.zero_le _)).lev (fun v => (Tf.atT.eV v).1) (fun v => (Tf.atT.eV v).2) k δ ∧
      (∀ v, ((k v : ℤ) : (D.mem u).A.Fv v) = (((t2xU v).symm (g v) : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v)) ∧
      ∀ c, (Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _)).y (t2xAc Tf hE g c)) : Cls (Tf.cls 0 (Nat.zero_le _)).lev) =
        Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _)).y c * δ)) ?_ ?_ ?_
  · rintro a b ⟨ka, δa, hda, hka, hca⟩ ⟨kb, δb, hdb, hkb, hcb⟩
    refine ⟨kb * ka, δb * δa, multi_diamond_mul _ _ _ hdb hda, fun v => ?_, fun c => ?_⟩
    · rw [Pi.mul_apply, Int.cast_mul, hka v, hkb v, Pi.mul_apply, map_mul, Units.val_mul, mul_comm]
    · have h1 := hca (t2xAc Tf hE b c)
      have h2 := class_mul_right_of_normalises (Tf.cls 0 (Nat.zero_le _)).lev ((Tf.cls 0 (Nat.zero_le _)).y c)
        ((Tf.cls 0 (Nat.zero_le _)).y (t2xAc Tf hE b c)) δb δa (fun κ hκ => multi_diamond_conj_mem _ _ _ hda κ hκ) (hcb c)
      have h3 : t2xAc Tf hE (a * b) c = t2xAc Tf hE a (t2xAc Tf hE b c) := by rw [map_mul]; rfl
      exact (congrArg (fun z => (Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _)).y z) : Cls (Tf.cls 0 (Nat.zero_le _)).lev)) h3).trans
        (h1.trans (h2.trans (congrArg (fun z => (Quotient.mk'' z : Cls (Tf.cls 0 (Nat.zero_le _)).lev)) (mul_assoc _ _ _))))
  · refine ⟨1, 1, multi_diamond_one _ _ _, fun v => ?_, fun c => ?_⟩
    · simp
    · rw [map_one, mul_one]
      rfl
  · intro v _
    obtain ⟨k0, hk0, δ0, hδ0⟩ := hE 0 (Nat.zero_le _) v ((t2xU v).symm (g v))
    refine ⟨Function.update 1 v k0, δ0, multi_diamond_of_is_diamond _ _ _ hplinj v hδ0, fun v' => ?_, fun c => ?_⟩
    · by_cases hv : v' = v
      · subst hv
        rw [Function.update_self, hk0, Pi.mulSingle_eq_same]
      · rw [Function.update_of_ne hv, Pi.mulSingle_eq_of_ne hv, map_one, Pi.one_apply, Int.cast_one, Units.val_one]
    · rw [group_action_mulSingle_eq_dilation]
      exact (Tf.val 0 (Nat.zero_le _)).dil v _ k0 hk0 c δ0 hδ0
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
