-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:29.071157+00:00
-- url     : https://prove2.me/submissions/05e58dee-95f1-468c-9b10-986de9247517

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
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution : ∀ (n : ℕ) (P : Submodule E S.V), finrank E P = n →
    (∀ x ∈ P, x ≠ 0 → S.hT x x ≠ 0) →
    ∃ u : Fin n → S.V, (∀ i j, i ≠ j → S.hT (u i) (u j) = 0) ∧ (∀ i, u i ≠ 0) ∧ (∀ i, u i ∈ P) ∧
      Submodule.span E (Set.range u) = P := by
  intro n
  induction n with
  | zero =>
    intro P hP _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [Submodule.finrank_eq_zero] at hP
    rw [hP]
    simp
  | succ n ih =>
    intro P hP han
    have hne : P ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hP
      omega
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxx := han x hxP hx0
    set P' : Submodule E S.V := P ⊓ orth S (Submodule.span E {x}) with hP'
    have hsup : Submodule.span E {x} ⊔ P' = P := by
      apply le_antisymm
      · exact sup_le ((Submodule.span_singleton_le_iff_mem x P).2 hxP) inf_le_left
      · intro y hy
        have hdec : y = (S.hT x y / S.hT x x) • x + (y - (S.hT x y / S.hT x x) • x) := by abel
        rw [hdec]
        refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)) ⟨?_, ?_⟩
        · exact P.sub_mem hy (P.smul_mem _ hxP)
        · rw [SetLike.mem_coe, c_mem_orth]
          intro v hv
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
          rw [map_smulₛₗ, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
          have : S.hT x y - S.hT x y / S.hT x x * S.hT x x = 0 := by field_simp; ring
          rw [this, mul_zero]
    have hinf : Submodule.span E {x} ⊓ P' = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨h1, h2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
      have h3 := c_mem_orth.1 h2.2 x (Submodule.mem_span_singleton_self x)
      rw [map_smul, smul_eq_mul] at h3
      have hc : c = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact h
        · exact absurd h hxx
      rw [hc, zero_smul]
      exact zero_mem _
    have hdim : finrank E P' = n := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span E {x}) P'
      rw [hsup, hinf, finrank_bot, finrank_span_singleton hx0, hP] at h
      omega
    obtain ⟨u', o', z', m', s'⟩ := ih P' hdim (fun y hy => han y hy.1)
    have hxu : ∀ j, S.hT x (u' j) = 0 := fun j =>
      c_mem_orth.1 (m' j).2 x (Submodule.mem_span_singleton_self x)
    refine ⟨Fin.cons x u', ?_, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simpa using hxu j'
      | succ i' =>
        induction j using Fin.cases with
        | zero => simpa using c_symm0 (hxu i')
        | succ j' => simpa using o' i' j' (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hx0
      · simpa using z' i'
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hxP
      · simpa using (m' i').1
    · rw [Fin.range_cons, Submodule.span_insert, s', hsup]
end Formalism.MainNotions.LatticeGluingRadicals
