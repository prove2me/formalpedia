-- Prove2me | solution 1 for GlobalTheory.SlopeGal.exists_top_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:21.157951+00:00
-- url     : https://prove2.me/submissions/0dc53e4c-aaa4-4c54-a09b-ce06c56fde9a

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_db.hex_90.Thm_Formalism_HN_degSupermod
import Theorems.hex_b1.hex_e2.Thm_Formalism_HN_finSup
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : V →+ E)
namespace GlobalTheory.SlopeGal
theorem _root_.solution {L : Submodule R V} (hL : Formalism.HN.IsLat ρ L) (h0 : L ≠ ⊥) :
    ∃ M : Submodule R V, M ≤ L ∧ M ≠ ⊥ ∧ Formalism.HN.deg ρ M = Formalism.HN.muMax ρ L * Formalism.HN.rk ρ M ∧
      ∀ N : Submodule R V, N ≤ L → Formalism.HN.muMax ρ L * Formalism.HN.rk ρ N ≤ Formalism.HN.deg ρ N → N ≤ M := by
  classical
  obtain ⟨h1, -, ⟨N₀, hN₀, hN₀', hs⟩, -⟩ := Formalism.HN.muChar R V E ρ L hL h0
  have hle := (h1 _).1 le_rfl
  obtain ⟨-, -, -, hrk, hbot, -⟩ := Formalism.HN.satBasic R V E ρ L hL
  set θ := Formalism.HN.muMax ρ L
  let S : Set (Submodule R V) := {N | N ≤ L ∧ θ * Formalism.HN.rk ρ N ≤ Formalism.HN.deg ρ N}
  obtain ⟨t, ht, hsup⟩ := Formalism.HN.finSup R V E ρ L S hL fun N hN => hN.1
  have hM : sSup S ∈ S := by
    rw [hsup]
    refine Finset.sup_induction (p := (· ∈ S)) ⟨bot_le, ?_⟩ (fun A hA B hB => ⟨sup_le hA.1 hB.1, ?_⟩)
      fun N hN => ht hN
    · rw [hbot, (hrk ⊥ bot_le).2 rfl]; simp
    · obtain ⟨e1, e2⟩ := Formalism.HN.degSupermod R V E ρ L A B hL hA.1 hB.1
      have e3 := hle (A ⊓ B) (inf_le_left.trans hA.1)
      have e4 : (Formalism.HN.rk ρ (A ⊔ B) : ℝ) = Formalism.HN.rk ρ A + Formalism.HN.rk ρ B - Formalism.HN.rk ρ (A ⊓ B) := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast e1
      have := hA.2
      have := hB.2
      rw [e4]
      linarith
  refine ⟨sSup S, hM.1, fun h => hN₀' (le_bot_iff.1 (h ▸ le_sSup ⟨hN₀.1, ?_⟩)), le_antisymm (hle _ hM.1) hM.2,
    fun N hN h => le_sSup ⟨hN, h⟩⟩
  have : (Formalism.HN.rk ρ N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hN₀' ((hrk N₀ hN₀.1).1 h)
  rw [← hs]
  exact (div_mul_cancel₀ _ this).le
end GlobalTheory.SlopeGal
