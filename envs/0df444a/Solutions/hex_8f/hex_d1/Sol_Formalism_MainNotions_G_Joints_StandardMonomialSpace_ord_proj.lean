-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.ord_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:51:44.763928+00:00
-- url     : https://prove2.me/submissions/27fc377a-868e-4c43-ad39-be2f1651679f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_95.hex_2c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_mem
import Theorems.hex_81.hex_43.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_disjoint
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_21.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_surj
import Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segRen_mul
import Theorems.hex_57.hex_bd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_word_ord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (R : Type) [CommRing R]
    (hPol : ∀ (n : ℕ) [NeZero n] (b : Fin (segN F j) → ℕ) (P : PPath n (segN F j) (segLL F j) b)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I → Psi R P.mu I ∈ Pol R n b)
    (m : ℤ → ℤ) (th o : ℤ → ℝ) (x : SegRing R r K)
    (hx : x ∈ Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs0 F j K m th)))
    (hx2 : x ∈ restrictSupport R (ordSet F j K o)) :
    x ∈ Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs F j K m th o)) := by
  have key : ∀ y ∈ Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs0 F j K m th)),
      suppProj R (ordSet F j K o) y ∈
        Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs F j K m th o)) := by
    intro y hy
    unfold XXZ at hy
    rw [Submodule.map_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨q, ⟨b', b'', ⟨P1, h1⟩, ⟨P2, h2⟩, hcond⟩, I', I'', hI', hI'', rfl⟩, rfl⟩ := hy
      obtain ⟨nu, ka⟩ := q
      simp only at h1 h2 hcond hI' hI''
      subst h1
      subst h2
      have e : (segRen F j R (r + K)).toLinearMap (PsiPl R P1.mu I' * PsiTan R P2.mu I'') =
          plEmb R r K (segRen F j R r (Psi R P1.mu I')) * nmEmb R r K (segRen F j R K (Psi R P2.mu I'')) :=
        segRen_mul F j _ _
      have hw := word_ord F j b' b'' _ (hPol r b' P1 I' hI') _ (hPol K b'' P2 I'' hI'')
      by_cases hord : ∀ i, ¬ F.IsW j (segE F j i) →
          (((if Even (segE F j i) then b'' i else b' i : ℕ)) : ℝ) ≤ o (segE F j i)
      · rw [suppProj_of_mem]
        · refine ⟨_, Submodule.subset_span ⟨(P1.mu, P2.mu), ⟨b', b'', ⟨P1, rfl⟩, ⟨P2, rfl⟩, fun i =>
            ⟨(hcond i).1, fun hW => ?_⟩⟩, I', I'', hI', hI'', rfl⟩, rfl⟩
          obtain ⟨cE, cO, cR⟩ := (hcond i).2 hW
          have ho := hord i hW
          refine ⟨fun he => ⟨cE he, ?_⟩, fun he => ⟨cO he, ?_⟩, cR⟩
          · rwa [if_pos he] at ho
          · rwa [if_neg he] at ho
        · rw [e, mem_restrictSupport_iff]
          intro mm hmm x hx hW
          obtain ⟨i, rfl⟩ := segE_surj F j hx
          rw [hw mm (Finset.mem_coe.mp hmm) i]
          exact hord i hW
      · rw [suppProj_of_disjoint R _ {mm | ∀ i, ordDeg mm (segE F j i) = if Even (segE F j i) then b'' i else b' i}]
        · exact Submodule.zero_mem _
        · rw [e, mem_restrictSupport_iff]
          intro mm hmm
          exact hw mm (Finset.mem_coe.mp hmm)
        · rw [Set.disjoint_left]
          intro mm h1 h2
          apply hord
          intro i hW
          rw [← h2 i]
          exact h1 _ (segE_mem F j i) hW
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  rw [← suppProj_of_mem R _ x hx2]
  exact key x hx
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
