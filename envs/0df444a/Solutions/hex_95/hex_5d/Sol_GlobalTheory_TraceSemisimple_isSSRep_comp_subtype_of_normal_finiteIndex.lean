-- Prove2me | solution 1 for GlobalTheory.TraceSemisimple.isSSRep_comp_subtype_of_normal_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:02.567129+00:00
-- url     : https://prove2.me/submissions/c20bc35a-a831-4c46-928b-0aaa1aa8bb89

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleRestrictNormalFiniteIndex
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d0.hex_c1.Thm_GlobalTheory_TraceSemisimple_isSSRep_of_trace_nondegenerate
import Theorems.hex_06.hex_43.Thm_GlobalTheory_TraceSemisimple_mem_spanAlg
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_TraceSemisimple_trace_nondegenerate_of_isSSRep
import Theorems.hex_00.hex_c0.Thm_ReciprocityTheory_L2DbarEstimates_Y_isNilpotent_of_trace_pow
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
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TraceSemisimple
namespace GlobalTheory.TraceSemisimple
theorem _root_.solution :
    ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (a : ℕ) (ρ : Γ →* GL (Fin a) k)
      (N : Subgroup Γ), N.Normal → N.FiniteIndex → IsSSRep ρ → IsSSRep (ρ.comp N.subtype) := by
  intro Γ k _ _ _ a ρ N hN hfin hρ
  let M : Γ → Matrix (Fin a) (Fin a) k := fun g => ((ρ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k)
  have hMmul : ∀ g h, M g * M h = M (g * h) := fun g h => by simp [M]
  have hMone : M 1 = 1 := by simp [M]
  have hMinv : ∀ g, M g⁻¹ * M g = 1 := fun g => by rw [hMmul, inv_mul_cancel, hMone]
  let S : Submodule k (Matrix (Fin a) (Fin a) k) :=
    Submodule.span k (Set.range fun n : N => M (n : Γ))
  have hSgen : ∀ n ∈ N, M n ∈ S := fun n hn => Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
  have hSmul : ∀ y ∈ S, ∀ z ∈ S, y * z ∈ S := by
    intro y hy z hz
    have h := Submodule.mul_mem_mul hy hz
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨n', rfl⟩, rfl⟩
    exact ⟨n * n', (hMmul _ _).symm⟩
  have hSconj : ∀ g : Γ, ∀ y ∈ S, M g * y * M g⁻¹ ∈ S := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      rw [hMmul, hMmul]
      exact hSgen _ (hN.conj_mem _ n.2 g)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul]; exact S.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact S.smul_mem c hy
  apply isSSRep_of_trace_nondegenerate
  intro x hx htr
  change x ∈ S at hx
  change ∀ n : N, (x * M n).trace = 0 at htr

  let I : Set (Matrix (Fin a) (Fin a) k) := {z | z ∈ S ∧ ∀ y ∈ S, (z * y).trace = 0}
  have hxI : x ∈ I := by
    refine ⟨hx, fun y hy => ?_⟩
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨n, rfl⟩ := hy; exact htr n
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, Matrix.trace_add, hy, hz, add_zero]
    | smul c y _ hy => rw [mul_smul_comm, Matrix.trace_smul, hy, smul_zero]
  have hIr : ∀ z ∈ I, ∀ y ∈ S, z * y ∈ I := fun z hz y hy =>
    ⟨hSmul z hz.1 y hy, fun w hw => by rw [mul_assoc]; exact hz.2 _ (hSmul y hy w hw)⟩
  have hIconj : ∀ g : Γ, ∀ z ∈ I, M g * z * M g⁻¹ ∈ I := by
    intro g z hz
    refine ⟨hSconj g z hz.1, fun y hy => ?_⟩
    have hy' : M g⁻¹ * y * M g⁻¹⁻¹ ∈ S := hSconj g⁻¹ y hy
    rw [inv_inv] at hy'
    have e : (M g * z * M g⁻¹ * y).trace = (z * (M g⁻¹ * y * M g)).trace := by
      rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [e]
    exact hz.2 _ hy'
  have hpow : ∀ g : Γ, ∀ j : ℕ, ∃ y ∈ I, (x * M g) ^ (j + 1) = y * M (g ^ (j + 1)) := by
    intro g j
    induction j with
    | zero => exact ⟨x, hxI, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨y * (M (g ^ (j + 1)) * x * M (g ^ (j + 1))⁻¹),
        hIr y hy _ (hIconj _ x hxI).1, ?_⟩
      rw [pow_succ (x * M g) (j + 1), e, pow_succ g (j + 1), ← hMmul (g ^ (j + 1)) g]
      have h1 := hMinv (g ^ (j + 1))
      calc y * M (g ^ (j + 1)) * (x * M g)
          = y * M (g ^ (j + 1)) * x * (M (g ^ (j + 1))⁻¹ * M (g ^ (j + 1))) * M g := by
            rw [h1]; simp only [mul_one, mul_assoc]
        _ = y * (M (g ^ (j + 1)) * x * M (g ^ (j + 1))⁻¹) * (M (g ^ (j + 1)) * M g) := by
            simp only [mul_assoc]
  have hm : 0 < N.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have htrΓ : ∀ g : Γ, (x * M g).trace = 0 := by
    intro g
    have hgm : g ^ N.index ∈ N := Subgroup.pow_index_mem N g
    have hnil : IsNilpotent ((x * M g) ^ N.index) := by
      apply ReciprocityTheory.L2DbarEstimates.Y.isNilpotent_of_trace_pow
      intro e he _
      obtain ⟨y, hy, hye⟩ := hpow g (N.index * e - 1)
      have h1 : N.index * e - 1 + 1 = N.index * e := by
        have : 1 ≤ N.index * e := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
        omega
      rw [h1] at hye
      rw [← pow_mul, hye]
      refine hy.2 _ (hSgen _ ?_)
      rw [pow_mul]
      exact N.pow_mem hgm e
    obtain ⟨e, he⟩ := hnil
    have hnil' : IsNilpotent (x * M g) := ⟨N.index * e, by rw [pow_mul, he]⟩
    exact (Matrix.isNilpotent_trace_of_isNilpotent hnil').eq_zero
  have hxΓ : x ∈ spanAlg ρ := by
    rw [mem_spanAlg]
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  exact trace_nondegenerate_of_isSSRep ρ hρ x hxΓ htrΓ
end GlobalTheory.TraceSemisimple
