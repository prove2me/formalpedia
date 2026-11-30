-- Prove2me | solution 1 for GlobalTheory.ShellMass.trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:30.547341+00:00
-- url     : https://prove2.me/submissions/a4b4dc38-0e0d-41d2-bfbe-61327c8ed420

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_ShellMass_smoothOn_contDiffAt
import Theorems.hex_9a.hex_d2.Thm_GlobalTheory_ShellMass_levi_add_fun
import Theorems.hex_bc.hex_c8.Thm_GlobalTheory_ShellMass_nonneg_of_null
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_7f.Thm_GlobalTheory_T_psh_extension_off_closed_set
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.ShellMass
theorem _root_.solution [CompactSpace X] [T2Space X] {Om : LocPot X} {Z : Set X} {u : X → ℝ} {M : ℝ} (hM : 2 ≤ M)
    (hZ : IsClosed Z) (hZ0 : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Z) = 0)
    (hO : IsPotential A Om) (hOp : IsPsh A Om) (hu : A.SmoothOn Zᶜ u) (hu0 : ∀ x, x ∉ Z → u x ≤ 0)
    (hp : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w,
      0 ≤ leviAt A Om j y w + levi (u ∘ (A.chart j).symm) y w)
    (hc : A.Smooth u ∨ ToBot Z u) :
    ∃ (v : X → ℝ) (η : ℝ), A.Smooth v ∧ IsPsh A (Om + LocPot.ofFun v) ∧ (∀ x, -M ≤ v x ∧ v x ≤ 0) ∧
      0 ≤ η ∧ η ≤ 1 / 4 ∧ (∀ x, x ∉ Z → -M + 2 ≤ u x → v x = u x - η) ∧ ∀ x, x ∉ Z → u x - η ≤ v x := by
  rcases hc with hs | hb
  · have h0 : ∀ x, u x ≤ 0 := by
      intro x
      obtain ⟨j, hj⟩ := A.cover x
      have := nonneg_of_null (A.chart j).open_target (hZ0 j) (f := fun y => -(u ∘ (A.chart j).symm) y)
        (fun y hy => (smoothOn_contDiffAt isOpen_univ hs j hy trivial).continuousAt.neg.continuousWithinAt)
        (fun y hy hn => neg_nonneg.2 (hu0 _ fun h => hn ⟨hy, h⟩)) _ ((A.chart j).map_source hj)
      simpa [(A.chart j).left_inv hj] using this
    obtain ⟨v, η, h1, h2, h3, h4, h5, h6, h7⟩ := GlobalTheory.T.psh_extension_off_closed_set e X A Om ∅ u M hM isClosed_empty hO hOp
      (by rw [Set.compl_empty]; exact hs) (fun x _ => h0 x) (by
        intro x j y hy w
        have hV : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Om.U x) :=
          (A.chart j).isOpen_inter_preimage_symm (Om.isOpen_U x)
        have hcd : ContDiffOn ℝ 2 ((fun z => Om.φ x z + u z) ∘ (A.chart j).symm)
            ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Om.U x) := fun y hy =>
          ((potSmoothAt A Om hO x j hy).add
            (smoothOn_contDiffAt isOpen_univ hs j hy.1 trivial)).contDiffWithinAt
        refine nonneg_of_null hV (hZ0 j)
          (f := fun y => levi ((fun z => Om.φ x z + u z) ∘ (A.chart j).symm) y w) ?_ ?_ y ⟨hy.1, hy.2.1⟩
        · exact (continuousOn_levi hV hcd).comp (f := fun y => (y, w)) (by fun_prop)
            fun y hy => ⟨hy, trivial⟩
        · intro y hy hn
          rw [levi_add_fun hO x j hy.1 hy.2 (smoothOn_contDiffAt isOpen_univ hs j hy.1 trivial)]
          exact hp j y hy.1 (fun h => hn ⟨hy.1, h⟩) w) (fun a => by simp)
    exact ⟨v, η, h1, h2, h3, h4, h5, fun x _ => h6 x (by simp), fun x _ => h7 x (by simp)⟩
  · exact GlobalTheory.T.psh_extension_off_closed_set e X A Om Z u M hM hZ hO hOp hu hu0 (by
      intro x j y hy w
      rw [levi_add_fun hO x j hy.1 hy.2.1 (smoothOn_contDiffAt hZ.isOpen_compl hu j hy.1 hy.2.2)]
      exact hp j y hy.1 hy.2.2 w) hb
end GlobalTheory.ShellMass
