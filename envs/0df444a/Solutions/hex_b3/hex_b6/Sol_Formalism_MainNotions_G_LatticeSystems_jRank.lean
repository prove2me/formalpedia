-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:29:00.413234+00:00
-- url     : https://prove2.me/submissions/8037c1fc-e137-416a-bb7f-0bbc3867fa87

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_e3.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_G_LatticeSystems_jr_card
import Theorems.hex_4f.hex_9e.Thm_Formalism_MainNotions_G_LatticeSystems_jr_tuple
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v0 : Fin G.P.nV) (h2 : G.FinClasses) (hE : JEquiv G) (hD : JDelta G) : JRank G := by
  classical
  intro reps hreps
  obtain ⟨-, -, d_mem, -, d_self, d_zero, -, -⟩ := hD
  obtain ⟨r1, r2, -⟩ := hreps
  have hQ : ∀ r : ↥reps, ∃ Q : jr_J G → G.P.Xsp, LinearIndependent G.O Q ∧ ∀ i, Q i ∈ G.P.Htup r.1.2 :=
    fun r => jr_tuple G v0 _ (r1 r.1 r.2)
  choose Q q1 q2 using hQ
  have hfin := mna_finite G h2
  have : Fintype (jr_J G) := Fintype.ofFinite _
  let Z : ↥reps × jr_J G → G.Fn := fun x => delta G x.1.1.1 x.1.1.2 (Q x.1 x.2)
  have hEb : EquivSys G G.P.Htup := hE (fun _ => 0) (fun _ => Slot.base)
  have hZ : ∀ x, Z x ∈ G.Mna := fun x => d_mem G.P.Htup hEb _ _ (r1 _ x.1.2) _ (q2 _ _)
  have hval : ∀ (r r0 : ↥reps) (j : jr_J G), Z (r, j) r0.1.1 r0.1.2 = if r = r0 then Q r0 j else 0 := by
    intro r r0 j
    by_cases h : r = r0
    · subst h
      rw [if_pos rfl]
      exact d_self _ _ _ (r1 _ r.2)
    · rw [if_neg h]
      apply d_zero
      by_contra hc
      have hc1 := not_not.1 (not_or.1 hc).1
      have hc2 := not_not.1 (not_or.1 hc).2
      exact h (Subtype.ext (r2 r.1 r.2 r0.1 r0.2 hc1.symm hc2))
  have hli : LinearIndependent G.O Z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x0
    have hev := congrFun (congrFun hc x0.1.1.1) x0.1.1.2
    rw [Fintype.sum_prod_type] at hev
    simp only [Finset.sum_apply, Pi.smul_apply, hval, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single x0.1] at hev
    · simp only [if_true] at hev
      exact Fintype.linearIndependent_iff.1 (q1 x0.1) (fun j => c (x0.1, j)) hev x0.2
    · intro r _ hr
      simp [hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hli' : LinearIndependent G.O (fun x => (⟨Z x, hZ x⟩ : ↥G.Mna)) :=
    LinearIndependent.of_comp G.Mna.subtype hli
  have hc := hli'.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card, jr_card] at hc
  exact hc
end Formalism.MainNotions.G.LatticeSystems
