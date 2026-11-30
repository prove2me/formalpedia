-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weight_zero_hwv_end_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:58.639211+00:00
-- url     : https://prove2.me/submissions/073e1854-de9b-4dbc-a8ea-092dff25eefa

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
import Theorems.hex_fd.hex_fc.Thm_Formalism_MainNotions_G_GLWeightTheory_sl2_string_nonvanishing
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c6.hex_3f.Thm_Formalism_MainNotions_G_GLWeightTheory_adjointEndAction_apply
import Theorems.hex_21.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_adjoint_end_isGLRep
import Theorems.hex_a2.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_highest_weight_line
import Theorems.hex_8f.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_scalar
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [NeZero n] [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V}
    {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) {f0 : Module.End (KK O) V}
    (hf : IsHWV (adjointEndAction E) 0 f0) : ∃ c : KK O, f0 = c • 1 := by
  have hA := adjoint_end_isGLRep hI.1
  have hz : ∀ a b, adjointEndAction E a b f0 = 0 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · exact hf.2.2 a b h
    · subst h
      have := mem_weightSpace_iff_diag_scalar.1 hf.2.1 a
      simpa using this
    · obtain ⟨m, hm, -, h2⟩ := sl2_string_nonvanishing hA.1 (ne_of_lt h) hf.1 hf.2.1 (hf.2.2 b a h)
      have hm0 : m = 0 := by simpa using hm.symm
      subst hm0
      simpa using h2
  have hcomm : ∀ a b x, f0 (E a b x) = E a b (f0 x) := by
    intro a b x
    have := congrArg (fun T : Module.End (KK O) V => T x) (hz a b)
    simp only [adjointEndAction_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
    exact (sub_eq_zero.1 this).symm
  have hU : ∀ u ∈ Umon E, ∀ x, f0 (u x) = u (f0 x) := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem g hg => obtain ⟨ab, rfl⟩ := hg; exact hcomm ab.1 ab.2
    | one => intro x; rfl
    | mul a b _ _ iha ihb => intro x; rw [Module.End.mul_apply, iha, ihb, Module.End.mul_apply]
  have hv : f0 v ∈ weightSp E lam := by
    rw [mem_weightSpace_iff_diag_scalar]; intro a
    rw [← hcomm, mem_weightSpace_iff_diag_scalar.1 hI.2.2.1.2.1 a, map_smul]
  obtain ⟨c, hc⟩ := irreducible_highest_weight_line hI hv
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  have h1 : (⊤ : Submodule (KK O) V) ≤ LinearMap.eqLocus f0 (c • (1 : Module.End (KK O) V)) := by
    rw [← hI.2.2.2]
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, hu, rfl⟩
    show f0 (u v) = (c • (1 : Module.End (KK O) V)) (u v)
    rw [hU u hu, hc, map_smul]; simp
  exact h1 Submodule.mem_top
end Formalism.MainNotions.G.GLWeightTheory
