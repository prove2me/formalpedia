-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafAWCutTw.twSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:11:10.848062+00:00
-- url     : https://prove2.me/submissions/cd35b476-32f2-4f11-9719-343137f2bf79

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
import Theorems.hex_cc.hex_41.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_map_mk
import Theorems.hex_f5.hex_be.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_single_pow
import Theorems.hex_10.hex_b6.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_sec_res
import Theorems.hex_84.hex_8a.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_res_comp
import Theorems.hex_53.hex_91.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_twF_loc
import Theorems.hex_a5.hex_97.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_loc_surj
import Theorems.hex_d2.hex_3e.Thm_LateralTheory_CohomologicalPurity_LeafAWCutTw_lift_ex
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_18.hex_3e.Thm_LateralTheory_EtaleFoundations_GenConn_inj_of
import Theorems.hex_3b.hex_34.Thm_LateralTheory_EtaleFoundations_GenConn_twF_map_mk
import Theorems.hex_13.hex_0a.Thm_LateralTheory_EtaleFoundations_OfRingsLoc_loc_surj
import Theorems.hex_1e.hex_7d.Thm_LateralTheory_EtaleFoundations_TwResExt_twuniq_pf
import Theorems.hex_c0.hex_e7.Thm_LateralTheory_EtaleFoundations_twF_gen_inj_of
import Theorems.hex_f0.hex_70.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_intersectionNumber_baseChange
import Theorems.hex_0f.hex_92.Thm_LateralTheory_Fin_EtaleSheafificationSectionsLocallyFromPresheaf_intersectionNumber_baseChange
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafAWCutTw
namespace LateralTheory.CohomologicalPurity.LeafAWCutTw
theorem _root_.solution : EtaleTateTwistSectionsLocallyGenerated := by
  intro q _ i
  have L := LateralTheory.Fin.EtaleLocalPropertyBasicClosure.intersectionNumber_baseChange
  refine ⟨fun U y => ?_, fun U ζ y => ?_, fun U _ ζ c hc => ?_, fun V U g ζ => ?_, fun U ζ ξ a h => ?_,
    fun M e hn hr => ?_⟩
  · refine L.2.2.2.2.1 U _ (L.2.1 U _ _ (loc_surj q i U y) fun V g ⟨x, hx⟩ => ?_)
    by_cases hne : Nonempty (Prim q Γ(V, ⊤))
    · obtain ⟨ζ⟩ := hne
      refine L.2.1 V _ _ (twF_loc q i V ζ x) fun W h ⟨c, hc⟩ => Or.inr ⟨ζ.map h.appTop.hom, c, ?_⟩
      rw [res_comp, ← hx]
      exact hc
    · refine L.1 V _ fun W h => Or.inl ?_
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hf : f = 0 := Finsupp.ext fun ζ => absurd ⟨ζ⟩ hne
      have h0 : Sec.res g y = 0 := by
        rw [← hx, hf, Submodule.Quotient.mk_zero]
        unfold ofRings.sec
        exact map_zero _
      rw [res_comp, h0]
      exact map_zero _
  · refine L.2.2.2.2.1 U _ (L.2.1 U _ _ (loc_surj q i U y) fun V g ⟨x, hx⟩ => ?_)
    refine L.2.1 V _ _ (twF_loc q i V (ζ.map g.appTop.hom) x) fun W h ⟨c, hc⟩ => ⟨c, ?_⟩
    have hp : (ζ.map g.appTop.hom).map h.appTop.hom = ζ.map (h ≫ g).appTop.hom := by
      apply Subtype.ext
      simp [Prim.map]
      rfl
    rw [res_comp, ← hx, ← hp]
    exact hc
  · have h1 : ((c : ZMod q).val • twGen i ζ) = c • twGen i ζ := by
      rw [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q)) c, ulift_smul_eq_nsmul]
      rfl
    have := GenConn.inj_of twF_gen_inj_of q U i ζ (a₁ := (c : ZMod q)) (a₂ := 0) (by
      simp only [h1, hc, ZMod.val_zero, zero_smul])
    exact (ZMod.natCast_eq_zero_iff c q).1 this
  · refine (sec_res (twF q i) g _).trans ?_
    rw [twF_map_mk, Finsupp.mapDomain_single]
    rfl
  · unfold twGen
    have := twF_single_pow q i Γ(U, ⊤) ζ ξ a h 1
    rw [ULift.one_down, one_mul] at this
    refine (congrArg (ofRings.sec (twF q i) U) this).trans ?_
    unfold ofRings.sec
    exact map_nsmul _ _ _
  · obtain ⟨φ, hφ⟩ := lift_ex i M e hn hr
    exact ⟨φ, hφ, fun ψ hψ => TwResExt.twuniq_pf q i M ψ φ fun U ζ => (hψ U ζ).trans (hφ U ζ).symm⟩
end LateralTheory.CohomologicalPurity.LeafAWCutTw
