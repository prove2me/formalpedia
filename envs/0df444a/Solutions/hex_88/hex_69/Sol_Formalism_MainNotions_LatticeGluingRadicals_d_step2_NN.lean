-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_step2_NN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:37.142644+00:00
-- url     : https://prove2.me/submissions/f14f123d-134f-4b56-afe5-5c0c4c0b7857

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_d6.hex_8d.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_z_X
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_d0.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_zero
import Theorems.hex_68.hex_b0.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_neg
import Theorems.hex_72.hex_48.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_orth_anti
import Theorems.hex_65.hex_31.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_z_orthX
import Theorems.hex_66.hex_40.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_X_orthX
import Theorems.hex_76.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_NN_of_int
import Theorems.hex_86.hex_a3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_BLat
import Theorems.hex_20.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_UU
import Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_TermHyp_hNd
import Theorems.hex_f7.hex_17.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_comp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Tn Tn' : ℕ} {F : LFlag S r (Tn : E)} {F' F'' : LFlag S r (Tn' : E)}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (H : d_TermHyp Λ g F F') (P : HeightOneSpectrum (𝓞 E))
    (hgP : (g : 𝓞 E) ∉ P.asIdeal) {al al' : E} (hal : d_PInt P ((Tn : E) * al))
    (hal' : d_PInt P ((Tn' : E) * al')) {y y' : S.V}
    (hy : y ∈ Ylift Λ F F') (hy' : y' ∈ Ylift' Λ F F') (h : SgRel F F' y y' al al') :
    d_NN Λ g F F' P (-al) al' y y' := by
  obtain ⟨x, hx, x', hx', e⟩ := (d_sg_comp H).1 h
  have hXU := a_X_le H.hU
  have hzU : F.fl.z ∈ UUE Λ F F' := by
    rw [show UUE Λ F F' = U2 F F' from H.hU]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hYY : y - al • F.fl.z - x = y' + al' • F'.fl.z + x' := by
    have e1 : y - al • F.fl.z - x = (y - y') + y' - al • F.fl.z - x := by abel
    rw [e1, e]
    abel
  have hYX : y - al • F.fl.z - x ∈ orth S (Xsp F) :=
    sub_mem (sub_mem (d_orth_anti le_sup_left hy.2) (Submodule.smul_mem _ _ (d_z_orthX F)))
      (d_X_orthX F hx)
  have hYX' : y' + al' • F'.fl.z + x' ∈ orth S (Xsp F') :=
    add_mem (add_mem (d_orth_anti le_sup_left hy'.2) (Submodule.smul_mem _ _ (d_z_orthX F')))
      (d_X_orthX F' hx')
  have hz1 : S.hT F.fl.z (y - al • F.fl.z - x) = (Tn : E) * al := by
    rw [map_sub, map_sub, map_smul, F.fl.z_norm, LinearMap.mem_ker.1 (a_z_X F hx),
      (a_mem_orth _ _).1 hy.2 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
      smul_eq_mul]
    ring
  have hz2 : S.hT F'.fl.z (y' + al' • F'.fl.z + x') = -((Tn' : E) * al') := by
    rw [map_add, map_add, map_smul, F'.fl.z_norm, LinearMap.mem_ker.1 (a_z_X F' hx'),
      (a_mem_orth _ _).1 hy'.2 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
      smul_eq_mul]
    ring
  refine d_NN_of_int H.lat H.glue H.hNd P (Y := y - al • F.fl.z - x) (Y' := y - al • F.fl.z - x)
    (sub_mem (sub_mem hy.1 (Submodule.smul_mem _ _ hzU)) (hXU.1 hx)) ?_ (by simp) ?_ ?_
  · refine d_int_BLat H.gen P (fun h => absurd h hgP) (fun _ => d_int_UU P ?_ ?_ ?_ ?_)
    · intro m hm
      rw [(a_mem_orth _ _).1 hYX m hm.2]
      exact d_PInt_zero P
    · rw [H.zt, hz1]
      exact hal
    · intro m hm
      rw [hYY, (a_mem_orth _ _).1 hYX' m hm.2]
      exact d_PInt_zero P
    · rw [H.zt', hYY, hz2]
      exact d_PInt_neg hal'
  · have e1 : y + (-al) • F.fl.z - (y - al • F.fl.z - x) = x := by rw [neg_smul]; abel
    rw [e1]; exact hx
  · rw [hYY]
    have e1 : y' + al' • F'.fl.z - (y' + al' • F'.fl.z + x') = -x' := by abel
    rw [e1]; exact neg_mem hx'
end Formalism.MainNotions.LatticeGluingRadicals
