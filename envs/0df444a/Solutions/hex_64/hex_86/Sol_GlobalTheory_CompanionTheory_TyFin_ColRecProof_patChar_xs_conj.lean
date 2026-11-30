-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.patChar_xs_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:24.187927+00:00
-- url     : https://prove2.me/submissions/d0231272-8a69-492f-bd98-e07e7dfe4e7f

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Theorems.hex_2c.hex_33.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_sum_sum_ite
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_conj_apply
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
theorem _root_.solution {N k a : ℕ} (hb : a + 1 < k) (p b q : Fin N) (hpv : (p : ℕ) = a)
    (hbv : (b : ℕ) = a + 1) (hqv : (q : ℕ) = k) (hbk : b ≠ q) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (u : GL (Fin N) K) (hlow : ∀ i j : Fin N, (j : ℕ) < i → (u : Matrix (Fin N) (Fin N) K) i j = 0) :
    patChar (Ea N k a t) ψ₀ (xs b q hbk (-t⁻¹) * u * (xs b q hbk (-t⁻¹))⁻¹) =
    patChar (fun i j => cutE K N k i j + if i = p ∧ j = q then t else 0) ψ₀ u := by
  have hpb : p ≠ b := fun e => by rw [e] at hpv; omega
  have hpt : ∀ i j : Fin N, Ea N k a t i j *
      ((xs b q hbk (-t⁻¹) * u * (xs b q hbk (-t⁻¹))⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
      (cutE K N k i j + if i = p ∧ j = q then t else 0) * (u : Matrix (Fin N) (Fin N) K) i j +
      ((if i = p ∧ j = q then (u : Matrix (Fin N) (Fin N) K) p b else 0) -
        (if i = p ∧ j = b then (u : Matrix (Fin N) (Fin N) K) p b else 0)) := by
    intro i j
    rw [xs_conj_apply]
    by_cases h1 : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h1
      have hE : Ea N k a t i j = t := by
        simp only [Ea]
        rw [if_pos ⟨hpv, hqv⟩]
      have hF : cutE K N k i j = 0 := by
        simp only [cutE]
        rw [if_neg (by omega)]
      rw [hE, hF]
      simp [hpb, hbk.symm]
      field_simp
    · by_cases h2 : i = p ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h2
        have hE : Ea N k a t i j = 0 := by
          simp only [Ea]
          rw [if_neg (by omega), if_neg (by omega)]
        have hF : cutE K N k i j = 1 := by
          simp only [cutE]
          rw [if_pos (by omega)]
        rw [hE, hF]
        simp [hpb, hbk, hbk.symm]
      · rw [if_neg h1, if_neg h1, if_neg h2]
        have h1' : ¬ ((i : ℕ) = a ∧ (j : ℕ) = k) := fun h =>
          h1 ⟨Fin.ext (h.1.trans hpv.symm), Fin.ext (h.2.trans hqv.symm)⟩
        have h2' : ¬ ((i : ℕ) = a ∧ (j : ℕ) = a + 1) := fun h =>
          h2 ⟨Fin.ext (h.1.trans hpv.symm), Fin.ext (h.2.trans hbv.symm)⟩
        by_cases h3 : (j : ℕ) = i + 1 ∧ (j : ℕ) ≠ k ∧ (i : ℕ) ≠ a
        · have hE : Ea N k a t i j = 1 := by
            simp only [Ea]
            rw [if_neg h1', if_pos h3]
          have hF : cutE K N k i j = 1 := by
            simp only [cutE]
            rw [if_pos ⟨h3.1, h3.2.1⟩]
          have hjq : j ≠ q := fun e => h3.2.1 (by rw [e, hqv])
          rw [hE, hF, if_neg hjq]
          by_cases hi : i = b
          · have hz : (u : Matrix (Fin N) (Fin N) K) q j = 0 := hlow _ _ (by
              have h4 := h3.1
              have h5 := h3.2.1
              rw [hi, hbv] at h4
              rw [hqv]
              omega)
            simp [hi, hz]
          · simp [hi]
        · have hE : Ea N k a t i j = 0 := by
            simp only [Ea]
            rw [if_neg h1', if_neg h3]
          have hF : cutE K N k i j = 0 := by
            simp only [cutE]
            rw [if_neg (by omega)]
          rw [hE, hF]
          simp
  unfold patChar
  congr 1
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sum_ite]
  ring
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
