-- Prove2me | solution 1 for GlobalTheory.Jet.UniqAlg.jm_theta_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:33.547026+00:00
-- url     : https://prove2.me/submissions/192b57d9-074c-4bf6-88a3-a19c3def4339

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlicesStatement
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraic
import Theorems.hex_14.hex_8b.Thm_GlobalTheory_Jet_UniqAlg_jm_positionE_apply
import Theorems.hex_63.hex_eb.Thm_GlobalTheory_Jet_UniqAlg_jm_arrE_apply
import Theorems.hex_20.hex_20.Thm_GlobalTheory_Jet_UniqAlg_jm_deriv
import Theorems.hex_42.hex_be.Thm_GlobalTheory_Jet_UniqAlg_jm_thetaA_apply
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.UniqAlg
section Arrays
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
private lemma sum_eq_sum_update_involutive {X M : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid M] {j : ℕ}
    (i : Fin j) (σ : X → X) (hσ : Function.Involutive σ) (g : (Fin j → X) → M) :
    ∑ α, g α = ∑ β, g (Function.update β i (σ (β i))) := by
  have hinv : Function.Involutive (fun β : Fin j → X => Function.update β i (σ (β i))) := by
    intro β
    simp [hσ (β i)]
  exact (Equiv.sum_comp (Function.Involutive.toPerm _ hinv) g).symm
private lemma sum_jmW_slotE_eq_sum_sub (E : Fin n → Fin n → Module.End ℂ V) {j : ℕ} (c d : Fin n) (F : Arr V n j)
    (i : Fin j) :
    ∑ α, jmW E α (factorAction i c d F α) =
      ∑ α, ((if d = (α i).1 then jmW E (Function.update α i (c, (α i).2)) else 0) -
        (if (α i).2 = c then jmW E (Function.update α i ((α i).1, d)) else 0)) (F α) := by
  simp only [jm_positionE_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_eq_sum_update_involutive i (fun x : Fin n × Fin n => (Equiv.swap c d x.1, x.2)) (by intro x; simp)]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rcases hb : β i with ⟨a, b⟩
    have hβ : Function.update β i (a, b) = β := by rw [← hb]; exact Function.update_eq_self i β
    by_cases h : a = d
    · subst h
      simp [hb, hβ]
    · have h' : d ≠ a := Ne.symm h
      simp [hb, h, h', Equiv.swap_apply_eq_iff]
  · rw [sum_eq_sum_update_involutive i (fun x : Fin n × Fin n => (x.1, Equiv.swap c d x.2)) (by intro x; simp)]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rcases hb : β i with ⟨a, b⟩
    have hβ : Function.update β i (a, b) = β := by rw [← hb]; exact Function.update_eq_self i β
    by_cases h : b = c
    · subst h
      simp [hb, hβ]
    · simp [hb, h, Equiv.swap_apply_eq_iff]
end Arrays
section Transfer
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ V')
  (ι : V →ₗ[ℂ] V') (u : V)
end Transfer
end GlobalTheory.Jet.UniqAlg
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.UniqAlg
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace GlobalTheory.Jet.UniqAlg
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) {j : ℕ} (c d : Fin n)
    (F : Arr V n j) : thetaA E j (arrE E j c d F) = E c d (thetaA E j F) := by
  rw [jm_thetaA_apply, jm_thetaA_apply]
  simp only [jm_arrE_apply, map_add, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [sum_jmW_slotE_eq_sum_sub]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have h2 := congrArg (fun T : Module.End ℂ V => T (F α)) (jm_deriv E hE c d j α)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]
  simp only [LinearMap.sub_apply]
end GlobalTheory.Jet.UniqAlg
