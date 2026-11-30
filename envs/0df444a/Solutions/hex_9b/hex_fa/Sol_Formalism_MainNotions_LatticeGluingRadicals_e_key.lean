-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.e_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:15:22.548428+00:00
-- url     : https://prove2.me/submissions/19eacf91-3d68-4eb4-b903-ff0160131d73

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
import Theorems.hex_9c.hex_01.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_castSucc
import Theorems.hex_c3.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_last
import Theorems.hex_54.hex_3b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_indep
import Theorems.hex_3e.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_disj
import Theorems.hex_4d.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_mem_span
import Theorems.hex_af.hex_e6.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_sum_alt
import Theorems.hex_31.hex_5e.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_sum_mem_Xplus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hc : IsFixedConv Λ g F)
    (hI : HInd F F') (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) {s : 𝓞 E}
    (hs1 : s - 1 ∈ Ideal.span {(g : 𝓞 E)}) (c : Fin (r + 1) → 𝓞 E) (u : S.V) (hu : u ∈ UU Λ F F')
    (h : s • ∑ b, c b • frameDifference F F' ξ b = (g : 𝓞 E) • u) (a : Fin (r + 1)) :
    (ξ.mulVec c) a ∈ Ideal.span {(g : 𝓞 E)} := by
  unfold UU at hu
  obtain ⟨p1, hp1, q1, hq1, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨p2, hp2, x0', hx0', rfl⟩ := Submodule.mem_sup.1 hp1
  obtain ⟨x0, hx0, q2, hq2, rfl⟩ := Submodule.mem_sup.1 hp2
  obtain ⟨o', rfl⟩ := Submodule.mem_span_singleton.1 hq1
  obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hq2
  rw [hz.2, hz'.2, e_sum_alt] at h
  set A := ∑ a, (ξ.mulVec c) a • frame F a with hA
  set A' := ∑ b, c b • frame F' b with hA'
  have hzX : F.fl.z ∈ Xplus F := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hzX' : F'.fl.z ∈ Xplus F' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hmem : s • A + (g : 𝓞 E) • (x0 + o • F.fl.z) ∈ Xplus F ⊓ Xplus F' := by
    constructor
    · exact (toO S (Xplus F)).add_mem
        ((toO S (Xplus F)).smul_mem _ (e_sum_mem_Xplus F _))
        ((toO S (Xplus F)).smul_mem _ ((toO S (Xplus F)).add_mem (Submodule.mem_sup_left hx0.2)
          ((toO S (Xplus F)).smul_mem _ hzX)))
    · have e : s • A + (g : 𝓞 E) • (x0 + o • F.fl.z) =
          s • A' - (g : 𝓞 E) • (x0' + o' • F'.fl.z) := by
        have h2 : s • A' - s • A = (g : 𝓞 E) • (x0 + o • F.fl.z) + (g : 𝓞 E) • (x0' + o' • F'.fl.z) := by
          rw [← smul_sub, h, ← smul_add]; congr 1; abel
        have h3 : s • A' = s • A + ((g : 𝓞 E) • (x0 + o • F.fl.z) + (g : 𝓞 E) • (x0' + o' • F'.fl.z)) := by
          rw [← h2]; abel
        rw [h3]; abel
      rw [e]
      exact (toO S (Xplus F')).sub_mem
        ((toO S (Xplus F')).smul_mem _ (e_sum_mem_Xplus F' _))
        ((toO S (Xplus F')).smul_mem _ ((toO S (Xplus F')).add_mem (Submodule.mem_sup_left hx0'.2)
          ((toO S (Xplus F')).smul_mem _ hzX')))
  rw [a_disj hI, Submodule.mem_bot] at hmem
  apply e_mem_span g hg
  intro P hP
  obtain ⟨c', -, hc1, heq⟩ := hc.1 P
  have hloc : x0 ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ F)) :=
    Formalism.HermitianLatticesTheory.locBasic_le_locS _ _ hx0
  rw [heq] at hloc
  obtain ⟨t, ht, htx⟩ := Formalism.HermitianLatticesTheory.locBasic_mem_locS.1 hloc
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).1 htx
  simp only [hc1 hP, one_smul] at hk
  have hsP : s ∉ P.asIdeal := by
    intro hs
    have h1 : (1 : 𝓞 E) ∈ P.asIdeal := by
      have : (1 : 𝓞 E) = s - (s - 1) := by ring
      rw [this]
      exact sub_mem hs ((Ideal.span_singleton_le_iff_mem _).2 hP hs1)
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  refine ⟨t * s, fun hts => (P.isPrime.mem_or_mem hts).elim ht hsP, ?_⟩
  let k' : Fin (r + 1) → 𝓞 E := Fin.snoc (α := fun _ => 𝓞 E) k (t * o)
  have hk' : ∑ a, k' a • frame F a = t • x0 + (t * o) • F.fl.z := by
    rw [Fin.sum_univ_castSucc, ← hk]
    simp [k', a_frame_castSucc, a_frame_last]
  have hsum : ∑ a, (t * s * (ξ.mulVec c) a + (g : 𝓞 E) * k' a) • frame F a = 0 := by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [hk', ← hA]
    have : t • (s • A + (g : 𝓞 E) • (x0 + o • F.fl.z)) = 0 := by rw [hmem, smul_zero]
    rw [← this]
    simp only [smul_add, mul_smul]
    rw [smul_comm (g : 𝓞 E) t x0, smul_comm (g : 𝓞 E) t (o • F.fl.z)]
  have hind := (a_frame_indep F F' hI).1
  have h0 := Fintype.linearIndependent_iff.1 hind
    (fun a => ((t * s * (ξ.mulVec c) a + (g : 𝓞 E) * k' a : 𝓞 E) : E)) (by
      rw [← hsum]
      exact Finset.sum_congr rfl fun a _ => IsScalarTower.algebraMap_smul E _ _) a
  have h1 : t * s * (ξ.mulVec c) a + (g : 𝓞 E) * k' a = 0 :=
    RingOfIntegers.coe_injective (by simpa using h0)
  rw [Ideal.mem_span_singleton']
  exact ⟨-k' a, by linear_combination -h1⟩
end Formalism.MainNotions.LatticeGluingRadicals
