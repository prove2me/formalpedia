-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:02.847887+00:00
-- url     : https://prove2.me/submissions/208835cb-c1a0-4d0e-ba30-520d15228283

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Theorems.hex_b9.hex_63.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_patChar_add_single
import Theorems.hex_0a.hex_56.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_mem_patSet_remove
import Theorems.hex_f2.hex_90.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_ncard_patSet_remove
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.ColRecProof
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {Φ Φ' : ι → ι → Prop} {p q : ι}
    (hΦ : IsPat Φ) (hΦ' : IsPat Φ') (hiff : ∀ i j, Φ' i j ↔ Φ i j ∧ ¬ (i = p ∧ j = q)) (hpq : Φ p q)
    (E : ι → ι → K) (ψ₀ : AddChar K ℂ) (χ : GL ι K → ℂ) (hψ : ψ₀ ≠ 1) :
    wh Φ' E ψ₀ χ = ∑ t : K, wh Φ (fun i j => E i j + if i = p ∧ j = q then t else 0) ψ₀ χ := by
  classical
  have hne : p ≠ q := by
    rintro rfl
    exact hΦ.1 p hpq
  have hprim : ψ₀.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc := ncard_patSet_remove (K := K) hΦ hΦ' hiff hpq
  have hS : ((patSet K Φ').ncard : ℂ) = (Fintype.card K : ℂ)⁻¹ * ((patSet K Φ).ncard : ℂ) := by
    rw [hc]; push_cast; field_simp
  have key : ∀ u : GL ι K, ∑ t : K, (if u ∈ patSet K Φ then
      (patChar E ψ₀ u * ψ₀ (t * (u : Matrix ι ι K) p q))⁻¹ * χ u else 0) =
      (Fintype.card K : ℂ) * (if u ∈ patSet K Φ' then (patChar E ψ₀ u)⁻¹ * χ u else 0) := by
    intro u
    by_cases hu : u ∈ patSet K Φ
    · have hs : ∑ t : K, (ψ₀ (t * (u : Matrix ι ι K) p q))⁻¹ =
          if (u : Matrix ι ι K) p q = 0 then (Fintype.card K : ℂ) else 0 := by
        have := AddChar.sum_mulShift (-(u : Matrix ι ι K) p q) hprim
        simp only [neg_eq_zero, Nat.cast_ite, Nat.cast_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← AddChar.map_neg_eq_inv]
        congr 1
        ring
      simp only [if_pos hu, mul_inv]
      have : ∀ t : K, (patChar E ψ₀ u)⁻¹ * (ψ₀ (t * (u : Matrix ι ι K) p q))⁻¹ * χ u =
          ((patChar E ψ₀ u)⁻¹ * χ u) * (ψ₀ (t * (u : Matrix ι ι K) p q))⁻¹ := fun t => by ring
      simp only [this]
      rw [← Finset.mul_sum, hs]
      by_cases h0 : (u : Matrix ι ι K) p q = 0
      · rw [if_pos h0, if_pos ((mem_patSet_remove hne hiff hpq u).2 ⟨hu, h0⟩)]; ring
      · rw [if_neg h0, if_neg fun h => h0 ((mem_patSet_remove hne hiff hpq u).1 h).2]; ring
    · have hu' : u ∉ patSet K Φ' := fun h => hu ((mem_patSet_remove hne hiff hpq u).1 h).1
      simp [hu, hu']
  unfold wh
  simp only [patChar_add_single]
  rw [← Finset.mul_sum, Finset.sum_comm, hS]
  simp only [key]
  rw [← Finset.mul_sum, mul_inv, inv_inv]
  field_simp
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
