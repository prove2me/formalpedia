-- Prove2me | solution 1 for CompanionTheory.Member.UnipotentColumnData.card_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:10.669795+00:00
-- url     : https://prove2.me/submissions/8acd2229-feeb-453d-95d6-772849c74a08

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
import Theorems.hex_d9.hex_71.Thm_CompanionTheory_Member_UnipotentColumnData_card_uni
import Theorems.hex_09.hex_29.Thm_CompanionTheory_Member_UnipotentColumnData_card_lt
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]
namespace CompanionTheory.Member.UnipotentColumnData
theorem _root_.solution {N : ℕ} (s k : ℕ) (hc : s + k < N) (P : Mt g N → Prop)
    (hP : ∀ M, P M ↔ IsUniUp M ∧ ∀ a, s ≤ a → a < s + k → entN M a (s + k) = 0) :
    (((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ))⁻¹ =
      (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹ := by
  have hQ := card_uni (fun p : Fin N × Fin N => s ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) = s + k) P (by
    intro M
    rw [hP]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h p hp hq
      have hlt : (p.1 : ℕ) < s + k := hq.2 ▸ Fin.lt_def.mp hp
      have hz := h p.1 hq.1 hlt
      rw [← hq.2] at hz
      simpa [entN] using hz
    · intro h a ha1 ha2
      have haN : a < N := by omega
      have hz := h (⟨a, haN⟩, ⟨s + k, hc⟩) (Fin.mk_lt_mk.mpr ha2) ⟨ha1, rfl⟩
      simpa [entN, haN, hc] using hz)
  have hcount : (Finset.univ.filter fun p : Fin N × Fin N =>
      p.1 < p.2 ∧ (s ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) = s + k)).card = k := by
    refine (Finset.card_bij (t := Finset.range k) (fun p _ => (p.1 : ℕ) - s) ?_ ?_ ?_).trans
      (Finset.card_range k)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨_, h1, h2, h3⟩ := hp
      rw [Fin.lt_def] at h1
      rw [Finset.mem_range]
      omega
    · intro p hp q hq h
      rw [Finset.mem_filter] at hp hq
      obtain ⟨_, hp1, hp2, hp3⟩ := hp
      obtain ⟨_, hq1, hq2, hq3⟩ := hq
      apply Prod.ext <;> apply Fin.ext <;> omega
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨(⟨s + b, by omega⟩, ⟨s + k, hc⟩), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), ?_, rfl⟩
        show s ≤ s + b
        omega
      · show s + b - s = b
        omega
  have hsplit : (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ (s ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) = s + k)).card +
      (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ ¬ (s ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) = s + k)).card = N * (N - 1) / 2 := by
    rw [← card_lt N, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h2.2 h1.2
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : g.Prime).ne_zero
  have hQ' : (Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card =
      g ^ (Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ ¬ (s ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) = s + k)).card := by
    convert hQ
  rw [hQ']
  rw [hcount] at hsplit
  rw [← hsplit, pow_add, Nat.cast_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), one_mul]
end CompanionTheory.Member.UnipotentColumnData
