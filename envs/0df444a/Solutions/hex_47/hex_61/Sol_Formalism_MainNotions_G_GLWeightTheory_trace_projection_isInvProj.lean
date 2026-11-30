-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.trace_projection_isInvProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:27:38.913146+00:00
-- url     : https://prove2.me/submissions/4eb2ddc9-fb46-4a8a-a518-e5159634f035

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
import Theorems.hex_8e.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_zero_hwv_end_scalar
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
section hw
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
private theorem trace_map_ring_hom_lemma [FiniteDimensional (KK O) V] (E : GLOps n (KK O) V) (a b : Fin n)
    (g : Module.End (KK O) V) : LinearMap.trace (KK O) V (adjointEndAction E a b g) = 0 := by
  have e : adjointEndAction E a b g = E a b * g - g * E a b := by
    simp [adjointEndAction]
  rw [e, map_sub, LinearMap.trace_mul_comm, sub_self]
private theorem t12_sc_lemma_2 (E : GLOps n (KK O) V) (a b : Fin n) (c : KK O) :
    adjointEndAction E a b (c • (1 : Module.End (KK O) V)) = 0 := by
  simp [adjointEndAction]
end hw
end Formalism.MainNotions.G.GLWeightTheory
end
end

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
    {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) : IsInvProj (adjointEndAction E) (traceInvariantProjection O V) := by
  have hU : ∀ u ∈ Umon (adjointEndAction E), u = 1 ∨
      ((∀ g, LinearMap.trace (KK O) V (u g) = 0) ∧ (∀ c : KK O, u (c • 1) = 0)) := by
    intro u hu
    unfold Umon at hu
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      right
      exact ⟨fun g => trace_map_ring_hom_lemma E a b g, fun c => t12_sc_lemma_2 E a b c⟩
    | one => left; rfl
    | mul x y _ _ hx hy =>
      rcases hy with rfl | ⟨hy1, hy2⟩
      · rw [mul_one]
        exact hx
      · right
        rcases hx with rfl | ⟨hx1, hx2⟩
        · rw [one_mul]
          exact ⟨hy1, hy2⟩
        · refine ⟨fun g => ?_, fun c => ?_⟩
          · have e : (x * y) g = x (y g) := rfl
            rw [e]
            exact hx1 _
          · have e : (x * y) (c • 1) = x (y (c • 1)) := rfl
            rw [e, hy2 c, map_zero]
  have hdim : (Module.finrank (KK O) V : KK O) ≠ 0 := by
    have hv : v ≠ 0 := hI.2.2.1.1
    have hpos : 0 < Module.finrank (KK O) V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hInv : ∀ g, traceInvariantProjection O V g =
      (LinearMap.trace (KK O) V g * (Module.finrank (KK O) V : KK O)⁻¹) • (1 : Module.End (KK O) V) := by
    intro g
    simp [traceInvariantProjection, LinearMap.smulRight_apply, smul_smul]
  refine ⟨fun x hx => ?_, fun mu hmu x hx => ?_⟩
  · unfold isoSub at hx
    refine Submodule.span_induction (p := fun x _ => traceInvariantProjection O V x = x) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨u, hu, f, hf, rfl⟩
      obtain ⟨c, rfl⟩ := weight_zero_hwv_end_scalar hI hf
      rcases hU u hu with rfl | ⟨_, hu2⟩
      · rw [Module.End.one_apply, hInv, map_smul, LinearMap.trace_one, smul_eq_mul, mul_assoc,
          mul_inv_cancel₀ hdim, mul_one]
      · rw [hu2, map_zero]
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro a x _ hx
      rw [map_smul, hx]
  · unfold isoSub at hx
    refine Submodule.span_induction (p := fun x _ => traceInvariantProjection O V x = 0) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨u, hu, f, hf, rfl⟩
      rw [hInv]
      rcases hU u hu with rfl | ⟨hu1, _⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hmu
        have ha' : mu a ≠ 0 := ha
        have hw := hf.2.1
        unfold weightSp at hw
        have hfa : adjointEndAction E a a f = (mu a : KK O) • f := by
          have h1 := (Submodule.mem_iInf _).mp hw a
          rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
          simpa using h1
        have htr : LinearMap.trace (KK O) V f = 0 := by
          have h0 := trace_map_ring_hom_lemma E a a f
          rw [hfa, map_smul, smul_eq_mul] at h0
          have hmu0 : (mu a : KK O) ≠ 0 := Int.cast_ne_zero.mpr ha'
          exact (mul_eq_zero.mp h0).resolve_left hmu0
        rw [Module.End.one_apply, htr, zero_mul, zero_smul]
      · rw [hu1, zero_mul, zero_smul]
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [map_smul, hx, smul_zero]
end Formalism.MainNotions.G.GLWeightTheory
