-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:22:40.790553+00:00
-- url     : https://prove2.me/submissions/5e48aa38-1fbb-4877-bb3c-2e5a5b2557c4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_LoopC_RowSplit_hsym
import Theorems.hex_5b.hex_49.Thm_GlobalTheory_LoopC_RowSplit_mem_orth_span
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_LoopC_RowSplit_star_int
import Theorems.hex_a0.hex_b3.Thm_GlobalTheory_LoopC_RowSplit_StarStable_zpow
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_LoopC_RowSplit_exists_split
import Theorems.hex_6c.hex_51.Thm_GlobalTheory_LoopC_RowSplit_Lsub_gmap_le
import Theorems.hex_1b.hex_68.Thm_GlobalTheory_LoopC_RowSplit_XLam_gmap
import Theorems.hex_0b.hex_ec.Thm_GlobalTheory_LoopC_RowSplit_ddS_ne_zero
import Theorems.hex_d6.hex_08.Thm_GlobalTheory_LoopC_RowSplit_starStable_ddS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ad.hex_98.Thm_Formalism_HermitianLatticesTheory_genusBasic
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), IsBase D u F0 → IsRowLat D F0 Λ → 1 ≤ Tu D u → ∃ n : ((hS D).V ≃ₗ[D.host.E] (hS D).V), FixFr D (lf D F0) n ∧ IsSplit D F0 (Formalism.HermitianLatticesTheory.gmap n Λ) ∧ IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap n Λ) := by
  rintro D u F0 Λ ⟨he, hz⟩ ⟨hgen, ⟨hl, hu, hlift, hloc, hprim⟩, hX⟩ -
  have h : IsHyp (S := hS D) F0.e D.sp.hypF := by
    rw [he]; exact ⟨D.sp.hyp_ee, D.sp.hyp_ff, D.sp.hyp_ef⟩
  have hXS : XS D F0 = idSpan (S := hS D) (fun a => (ddS D ^ ((D.R.rS : ℤ) - (a : ℕ)))⁻¹) F0.e := by
    simp only [XS, idSpan, _root_.zpow_neg]
  have hfz : ∀ a, (hS D).hT (D.sp.hypF a) F0.z = 0 := by
    intro a
    rw [hz]
    show (hS D).hT (D.sp.hypF a) ((D.cOf u)⁻¹ • D.sp.zm) = 0
    rw [map_smul, ← hsym, (D.sp.hyp_orthz a).2]
    simp
  have hzo : F0.z ∈ orth (hS D) F0.X := mem_orth_span.2 (by rintro _ ⟨a, rfl⟩; exact F0.z_orth a)
  have hXo : ∀ x ∈ F0.X, x ∈ orth (hS D) F0.X := by
    intro x hx
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨b, rfl⟩
    exact mem_orth_span.2 (by rintro _ ⟨a, rfl⟩; exact F0.e_iso a b)
  obtain ⟨n, hn, hne, hnz, hq, hs⟩ := exists_split (S := hS D) D.sp.cm.cmUnram h F0.z_orth hfz
    (B := fun a => ddS D ^ ((D.R.rS : ℤ) - (a : ℕ))) (fun a => zpow_ne_zero _ (ddS_ne_zero D))
    (fun a => (starStable_ddS D).zpow (ddS_ne_zero D) _) hl hu hlift.1 (hX.trans hXS) (by
      intro c x hx hm
      apply hprim c
      refine ⟨?_, Submodule.smul_mem (orth (hS D) F0.X) c hzo⟩
      have e : c • F0.z = (x + c • F0.z) + -x := by abel
      show c • F0.z ∈ _
      rw [e]
      exact Submodule.add_mem_sup ⟨hm, Submodule.add_mem (orth (hS D) F0.X) (hXo x hx)
        (Submodule.smul_mem _ c hzo)⟩ (F0.X.neg_mem hx))
  have hnX : ∀ x ∈ F0.X, n x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hne a
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hXL := XLam_gmap (lf D F0) Λ n hnX
  obtain ⟨-, -, -, hu', hl'⟩ := Formalism.HermitianLatticesTheory.isomAct _ _ _ (hS D).hT n hn Λ
  obtain ⟨heq, hsg, -⟩ := Formalism.HermitianLatticesTheory.genusBasic (𝓞 D.host.E) D.host.E _ (hS D).hT (hS D).herm
    (fun r => ⟨⟨_, star_int r.isIntegral_coe⟩, rfl⟩)
  refine ⟨n, ⟨hn, fun b => ?_, hq⟩, ?_, ⟨hl'.2 hl, heq.trans hgen.2 (hsg Λ n hn)⟩,
    ⟨hl'.2 hl, hu'.2 hu, ⟨⟨_, hlift.1, hnz⟩, rfl⟩, ?_, fun c hc => ?_⟩, hXL.trans hX⟩
  · refine Fin.lastCases ?_ (fun a => ?_) b
    · simpa [frame, FlagG.fvec] using hnz
    · simpa [frame, FlagG.fvec] using hne a
  · unfold IsSplit
    rw [hXS, Wb, ← he]
    exact hs
  · rw [hXL]; exact hloc
  · exact hprim c (Lsub_gmap_le (lf D F0) Λ n hn hnX hq hc)
end GlobalTheory.LoopC.RowSplit
