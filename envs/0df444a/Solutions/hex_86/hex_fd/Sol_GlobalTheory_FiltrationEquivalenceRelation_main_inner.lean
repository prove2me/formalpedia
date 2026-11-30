-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.main_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:55.774825+00:00
-- url     : https://prove2.me/submissions/d2158bf9-d23c-4d30-864e-cc402795ea04

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_pr
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_55.hex_7c.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_zero_iff
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_CK_comm
import Theorems.hex_9e.hex_2e.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_Cas_comm
import Theorems.hex_73.hex_18.Thm_GlobalTheory_FiltrationEquivalenceRelation_crude
import Theorems.hex_bd.hex_c6.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_fd
import Theorems.hex_29.hex_ae.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_N
import Theorems.hex_97.hex_d0.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_U
import Theorems.hex_42.hex_61.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_mono
import Theorems.hex_42.hex_05.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_one
import Theorems.hex_1e.hex_cd.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_K
import Theorems.hex_62.hex_29.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_le_st
import Theorems.hex_08.hex_3b.Thm_GlobalTheory_FiltrationEquivalenceRelation_hw_shift
import Theorems.hex_f6.hex_9c.Thm_GlobalTheory_FiltrationEquivalenceRelation_hw_mem
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_self
import Theorems.hex_2c.hex_c2.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_le_K
import Theorems.hex_c1.hex_8f.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_K
import Theorems.hex_61.hex_0b.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_wt
import Theorems.hex_1b.hex_99.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_line
import Theorems.hex_4f.hex_2f.Thm_GlobalTheory_FiltrationEquivalenceRelation_numeric
import Theorems.hex_82.hex_bc.Thm_GlobalTheory_FiltrationEquivalenceRelation_adj_Eab
import Theorems.hex_e7.hex_95.Thm_GlobalTheory_FiltrationEquivalenceRelation_Eab_mul
import Theorems.hex_88.hex_6c.Thm_GlobalTheory_FiltrationEquivalenceRelation_act_eq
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (hlie : IsLieAct act)
    (hadj : ∀ Z x y, ⟪act Z x, y⟫_ℂ = ⟪x, act (adjZ Z) y⟫_ℂ) {lam : Ix p q → ℚ} (hl : IsParam lam)
    (g1 : GapGt lam (((p + q : ℕ) : ℝ) ^ 3 / 24 + 1)) (g2 : GapGt lam (((p + q : ℕ) : ℝ) - 1)) (u : V)
    (hfin : ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ u ∈ W ∧ KStable act W)
    (hu : u ∈ hwSub act (blattner lam))
    (hcas : casimir act u = ((normSq lam - rhoSq (p + q) : ℚ) : ℂ) • u) :
    (∀ Q ≤ GlobalTheory.FockAlg.genSub act {u}, (∀ Z, ∀ y ∈ Q, act Z y ∈ Q) → u ∉ Q → Q = ⊥) ∧
    ∀ μ : Ix p q → ℚ, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
      ∀ x ∈ GlobalTheory.FockAlg.genSub act {u}, x ∈ hwSub act μ → x ∈ S := by
  set E : Ix p q → Ix p q → Module.End ℂ V := fun a b => act (Eab a b) with hE
  have h : Rep E := by
    refine ⟨fun a b c d => ?_, fun a b hab x y => ?_, fun a b hab x y => ?_⟩
    · simp only [hE]
      rw [← hlie, Eab_mul, Eab_mul, map_sub, apply_ite act, apply_ite act, map_zero]
    · simp only [hE]; rw [hadj, adj_Eab, if_pos hab]
    · simp only [hE]; rw [hadj, adj_Eab, if_neg hab]; simp
  have toHw : ∀ (μ : Ix p q → ℚ) (x : V), x ∈ hwSub act μ → Hw E (fun a => (μ a : ℝ)) x := by
    intro μ x hx
    simp only [hwSub, wtSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact ⟨fun a => by rw [Complex.ofReal_ratCast]; exact hx.1 a, hx.2⟩
  have hu' := toHw _ u hu
  have hU := Low_K h hu'
  obtain ⟨W, hW, huW, hWK⟩ := hfin
  haveI : FiniteDimensional ℂ (Low E u) := Submodule.finiteDimensional_of_le
    (Low_le_K huW fun a b hab x hx => hWK _ (fun i j hij => by
      rw [Eab, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij hab) x hx)
  obtain ⟨π, hπ⟩ := exists_pr (Low E u)
  have hC : ∀ v ∈ Low E u, CK E v = (casK (fun a => ((blattner lam a : ℚ) : ℝ)) : ℂ) • v := by
    intro v hv
    refine Module.End.mem_eigenspace_iff.mp (Low_le_K (Module.End.mem_eigenspace_iff.mpr (hu'.CK h))
      (fun a b hab x hx => ?_) hv)
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← h.CK_comm hab, hx, map_smul]
  have hCas : ∀ v ∈ Fil E (Low E u) 2,
      Cas E v = ((((normSq lam - rhoSq (p + q) : ℚ) : ℝ)) : ℂ) • v := by
    have st : ∀ a b, ∀ x ∈ (Cas E).eigenspace ((((normSq lam - rhoSq (p + q) : ℚ) : ℝ)) : ℂ),
        E a b x ∈ (Cas E).eigenspace ((((normSq lam - rhoSq (p + q) : ℚ) : ℝ)) : ℂ) := by
      intro a b x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [← h.Cas_comm, hx, map_smul]
    intro v hv
    refine Module.End.mem_eigenspace_iff.mp (Fil_le_st (Low_le_K
      (Module.End.mem_eigenspace_iff.mpr ?_) fun a b _ => st a b) st 2 hv)
    rw [Complex.ofReal_ratCast]; exact hcas
  have hb : ∀ ν, ∀ y ∈ Fil E (Low E u) 2, Hw E ν y → Ph E π 1 y ≠ 0 →
      casK (fun a => ((blattner lam a : ℚ) : ℝ)) + ((p + q : ℕ) : ℝ) + 2 ≤ casK ν := by
    intro ν y hy hw h0
    obtain ⟨c, d, hcd, hν⟩ := hw_shift h hU hπ (Low_wt h hu') hw h0
    exact numeric hl g1 g2 hcd hν (crude h hw (fun k => h0 (by simp [k])) (hCas y hy) lam)
  have stZ : ∀ S : Submodule ℂ V, (∀ a b, ∀ x ∈ S, E a b x ∈ S) → ∀ Z, ∀ x ∈ S, act Z x ∈ S := by
    intro S hS Z x hx
    rw [act_eq]
    exact S.sum_mem fun a _ => S.sum_mem fun b _ => S.smul_mem _ (hS a b x hx)
  have gen_le : ∀ S : Submodule ℂ V, u ∈ S → (∀ a b, ∀ x ∈ S, E a b x ∈ S) →
      GlobalTheory.FockAlg.genSub act {u} ≤ S := fun S h1 h2 =>
    sInf_le ⟨Set.singleton_subset_iff.mpr h1, stZ S h2⟩
  have hgen : ∀ x ∈ GlobalTheory.FockAlg.genSub act {u}, ∃ j, x ∈ Fil E (Low E u) j := by
    intro x hx
    rw [← Submodule.mem_iSup_of_directed _ Fil_mono.directed_le]
    refine gen_le _ (Submodule.mem_iSup_of_mem 1 (Fil_U 0 (Low_self u))) (fun a b y hy => ?_) hx
    obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ Fil_mono.directed_le).mp hy
    by_cases hab : sameBlock a b
    · exact Submodule.mem_iSup_of_mem j (Fil_K h hU j a b hab y hj)
    · have := Fil_N a b hj
      simp only [Nc, hab, if_false] at this
      exact Submodule.mem_iSup_of_mem (j + 1) this
  refine ⟨fun Q hQ hst huQ => ?_, fun μ => ?_⟩
  · have horth : u ∈ Qᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨j, hj⟩ := hgen y (hQ hy)
      haveI := Fil_fd (E := E) (U := Low E u) j
      haveI : FiniteDimensional ℂ ↥(Q ⊓ Fil E (Low E u) j) :=
        Submodule.finiteDimensional_of_le inf_le_right
      have hK : KSt E (Q ⊓ Fil E (Low E u) j) :=
        KSt.inf (fun a b _ x hx => hst _ x hx) (Fil_K h hU j)
      obtain ⟨ρ, hρ⟩ := exists_pr (Q ⊓ Fil E (Low E u) j)
      have hw := hρ.hw h hK hu'
      have hm := Fil_one (hw_mem h hU hπ hC hb (k := 1) (by push_cast; linarith) hw (hρ.1 u).2)
      obtain ⟨c, hc⟩ := Low_line h hu' hm hw
      have hc0 : c = 0 := by
        by_contra hc0
        exact huQ ((Q.smul_mem_iff hc0).mp (hc ▸ (hρ.1 u).1))
      rw [hc0, zero_smul] at hc
      exact (Submodule.mem_orthogonal _ _).mp (hρ.zero_iff.mp hc) y ⟨hy, hj⟩
    have hle : GlobalTheory.FockAlg.genSub act {u} ≤ Qᗮ := gen_le _ horth fun a b x hx => by
      rw [Submodule.mem_orthogonal'] at hx ⊢
      intro y hy
      simp only [hE]
      rw [hadj]
      exact hx _ (hst _ y hy)
    rw [eq_bot_iff]
    intro y hy
    have := (Submodule.mem_orthogonal _ _).mp (hle (hQ hy)) y hy
    rwa [inner_self_eq_zero] at this
  · obtain ⟨k, hk⟩ := exists_nat_gt
      ((casK (fun a => (μ a : ℝ)) - casK (fun a => ((blattner lam a : ℚ) : ℝ))) / 2)
    refine ⟨Fil E (Low E u) k, Fil_fd k, fun x hx hw => ?_⟩
    obtain ⟨j, hj⟩ := hgen x hx
    exact hw_mem h hU hπ hC hb (by linarith) (toHw μ x hw) hj
end GlobalTheory.FiltrationEquivalenceRelation
