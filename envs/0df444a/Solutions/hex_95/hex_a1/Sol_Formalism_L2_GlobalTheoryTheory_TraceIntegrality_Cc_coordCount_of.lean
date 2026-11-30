-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.coordCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:46:45.243573+00:00
-- url     : https://prove2.me/submissions/73075eaa-5a1f-47f1-be67-ddad70326af9

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Theorems.hex_3f.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_natAbs_norm_eq_prod
import Theorems.hex_a6.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_had_gram
import Theorems.hex_1e.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_prod_le_of_mean
import Theorems.hex_1d.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gram_det_ne
import Theorems.hex_75.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gram_int
import Theorems.hex_00.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_key_between
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_between_finite_card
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
theorem _root_.solution (S : HSpace E) (q : ℕ) (ρ B2 : ℝ) (hρ : 0 ≤ ρ) (hF : GramFac S)
    (hB : ρ ^ (Module.finrank ℚ E * S.rank * S.rank) ≤ Real.exp B2) : CoordCount S q ρ B2 := by
  classical
  let Good : Matrix (Fin S.rank) (Fin S.rank) E → Submodule (𝓞 E) (Fin S.rank → E) → Prop := fun G C ↦
    ∃ (L : Submodule (𝓞 E) S.V) (b : Module.Basis (Fin S.rank) E S.V), Submodule.IsLattice E L ∧ LatT S q L ∧
      (∀ c, b c ∈ L) ∧ (∀ c, meanAbs (S.hT (b c) (b c)) ≤ ρ) ∧ keyOf S b L = (G, C)
  let St : Matrix (Fin S.rank) (Fin S.rank) E → Set (Submodule (𝓞 E) (Fin S.rank → E)) := fun G ↦ {C | Good G C}
  have hbound : ∀ (L : Submodule (𝓞 E) S.V) (b : Module.Basis (Fin S.rank) E S.V), Submodule.IsLattice E L →
      LatT S q L → (∀ c, b c ∈ L) → (∀ c, meanAbs (S.hT (b c) (b c)) ≤ ρ) →
      (St (keyOf S b L).1).Finite ∧ ((St (keyOf S b L).1).ncard : ℝ) ≤ Real.exp B2 := by
    intro L b hL hq hbL hbs
    set G : Matrix (Fin S.rank) (Fin S.rank) E := (keyOf S b L).1 with hG
    have hint := gram_int S q L b hq hbL
    choose Gm0 hGm using hint
    set Gm : Matrix (Fin S.rank) (Fin S.rank) (𝓞 E) := Matrix.of Gm0 with hGm0
    have hGmG : Gm.map ((↑) : 𝓞 E → E) = G := by
      ext i j
      exact hGm i j
    have hdet : (Gm.map ((↑) : 𝓞 E → E)).det ≠ 0 := by
      rw [hGmG]; exact gram_det_ne S b
    obtain ⟨hfin, hcard⟩ := between_finite_card Gm hdet
    rw [hGmG] at hfin hcard
    have hsub : St G ⊆ Between G := by
      rintro C ⟨L', b', hL', hq', hbL', _, hk⟩
      have := key_between S q L' b' hL' hq' hbL'
      rw [hk] at this
      exact this
    refine ⟨hfin.subset hsub, ?_⟩
    have h1 : ((St G).ncard : ℝ) ≤ ((Algebra.norm ℤ Gm.det).natAbs : ℝ) ^ S.rank := by
      exact_mod_cast (Set.ncard_le_ncard hsub hfin).trans hcard
    have hdetE : ((Gm.det : 𝓞 E) : E) = G.det := by
      rw [← hGmG]
      exact RingHom.map_det (algebraMap (𝓞 E) E) Gm
    have h2 : ((Algebra.norm ℤ Gm.det).natAbs : ℝ) ≤ ρ ^ (Module.finrank ℚ E * S.rank) := by
      rw [natAbs_norm_eq_prod, hdetE]
      refine le_trans (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun φ _ ↦ had_gram S hF φ b G fun i j ↦ rfl) ?_
      exact prod_le_of_mean S b hρ hbs
    refine h1.trans (le_trans ?_ hB)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 _
  refine ⟨fun G ↦ if h : (St G).Finite ∧ ((St G).ncard : ℝ) ≤ Real.exp B2 then h.1.toFinset else ∅, ?_, ?_⟩
  · intro G
    dsimp only
    split_ifs with h
    · rw [← Set.ncard_eq_toFinset_card _ h.1]
      exact h.2
    · simp [(Real.exp_pos B2).le]
  · intro L b hL hq hbL hbs
    have hgood : (keyOf S b L).2 ∈ St (keyOf S b L).1 := ⟨L, b, hL, hq, hbL, hbs, rfl⟩
    dsimp only
    rw [dif_pos (hbound L b hL hq hbL hbs), Set.Finite.mem_toFinset]
    exact hgood
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
