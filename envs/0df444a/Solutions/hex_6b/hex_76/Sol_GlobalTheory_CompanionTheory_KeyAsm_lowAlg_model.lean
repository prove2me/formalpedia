-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.lowAlg_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:51.749601+00:00
-- url     : https://prove2.me/submissions/31cf1db3-9914-43a7-94d6-15cc2a0f054e

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_1c.hex_75.Thm_GlobalTheory_CompanionTheory_KeyAsm_lword_coe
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
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution (hL : LowAlg) (hH : HolFacts) (μ : Fin n → ℤ) (η : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hB : B ∈ Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lw w (PhiO μ)))
    (hw : ∀ c, lop (Matrix.single c c 1) B = (η c : ℂ) • B) (h0 : B ≠ 0) :
    InCone (fun a => ((μ a : ℤ) : ℝ)) η ∧ (η = (fun a => ((μ a : ℤ) : ℝ)) → ∃ c : ℂ, B = c • PhiO μ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hH n μ
  let L : Fin n → Fin n → Module.End ℂ (OmF n) := fun a b => lopL h1 (Matrix.single a b 1)
  let Φ : OmF n := ⟨PhiO μ, h3⟩
  have hmap : Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lw w (PhiO μ)) =
      (Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lword L w Φ)).map (OmF n).subtype := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext w
    exact (lword_coe h1 Φ w).symm
  rw [hmap] at hB
  obtain ⟨x, hx, rfl⟩ := hB
  have hGl : IsGlRep L := by
    intro a b c d
    refine LinearMap.ext fun F => Subtype.ext ?_
    have h := h2 F a b c d F.2
    by_cases hbc : b = c <;> by_cases hda : d = a
    · simp only [if_pos hbc, if_pos hda] at h ⊢
      exact h
    · simp only [if_pos hbc, if_neg hda] at h ⊢
      exact h
    · simp only [if_neg hbc, if_pos hda] at h ⊢
      exact h
    · simp only [if_neg hbc, if_neg hda] at h ⊢
      exact h
  have hd : ∀ a, L a a Φ = (((μ a : ℤ) : ℝ) : ℂ) • Φ := by
    intro a
    refine Subtype.ext ?_
    have := h4 a
    simpa [L, Φ, lopL] using this
  have hl : ∀ a b, b < a → L a b Φ = 0 := fun a b hab => Subtype.ext (h5 a b hab)
  have hx0 : x ≠ 0 := fun h => h0 (by simp [h])
  have hwx : ∀ c, L c c x = (η c : ℂ) • x := fun c => Subtype.ext (hw c)
  obtain ⟨r1, r2⟩ := hL n (OmF n) L (fun a => ((μ a : ℤ) : ℝ)) η Φ x hGl hd hl hx hwx hx0
  refine ⟨r1, fun he => ?_⟩
  obtain ⟨c, hc⟩ := r2 he
  exact ⟨c, congrArg Subtype.val hc⟩
end GlobalTheory.CompanionTheory.KeyAsm
