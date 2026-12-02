-- Prove2me | solution 1 for Formalism.MainNotions.linkGLOBAL_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:05:41.567873+00:00
-- url     : https://prove2.me/submissions/0b004c98-c51f-41c8-a265-6d0f7538a8d8

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_a6.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SlopesMFOfCountFam
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Theorems.hex_1e.hex_47.Thm_Formalism_MainNotions_Lnk_nuCommensF_of
import Theorems.hex_7d.hex_90.Thm_Formalism_MainNotions_ramRankF_of
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_2c.hex_1e.Thm_Formalism_MainNotions_GlobalTheoryTheory_countF_fam
import Theorems.hex_2c.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_gram0Def
import Theorems.hex_2e.hex_86.Thm_Formalism_MainNotions_GlobalTheoryTheory_muRank_of_chosen
import Theorems.hex_7b.hex_fa.Thm_Formalism_MainNotions_Lnk_askIsF
import Theorems.hex_77.hex_77.Thm_Formalism_MainNotions_Lnk_charF
import Theorems.hex_07.hex_5f.Thm_Formalism_MainNotions_Lnk_dl_of_chosen
import Theorems.hex_28.hex_b4.Thm_Formalism_MainNotions_Lnk_frameF_of
import Theorems.hex_ad.hex_60.Thm_Formalism_MainNotions_Lnk_ioNonnegF
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_23.hex_0e.Thm_Formalism_MainNotions_Lnk_losses_family_of_division_side
import Theorems.hex_69.hex_ec.Thm_Formalism_MainNotions_Lnk_matKF_of
import Theorems.hex_84.hex_11.Thm_Formalism_MainNotions_Lnk_nuFullF_of
import Theorems.hex_c0.hex_45.Thm_Formalism_MainNotions_Lnk_rrRankF_of
import Theorems.hex_9b.hex_99.Thm_Formalism_MainNotions_Lnk_slopes_family_of_division_side
import Theorems.hex_c9.hex_62.Thm_Formalism_MainNotions_StandardLattice_column_lemma_family_of_definite
import Theorems.hex_c4.hex_f1.Thm_Formalism_MainNotions_TaylorLogMetric_AdmF_of
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_43.hex_c6.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_e7.hex_3f.Thm_Formalism_MainNotions_flipTwoThree_injectivity_family_of_theorem
import Theorems.hex_98.hex_db.Thm_Formalism_MainNotions_flipTwoThree_norm_bound_family_of_theorem
import Theorems.hex_a7.hex_61.Thm_Formalism_MainNotions_flipTwoThree_slopesMF_of_count_fam
import Theorems.hex_c0.hex_50.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_column_lemma
import Theorems.hex_e5.hex_cb.Thm_Formalism_MainNotions_flipTwoThree_theta_condition_family_of_linked
import Theorems.hex_14.hex_97.Thm_Formalism_MainNotions_flipTwoThree_theta_norm_family_of_linked
import Theorems.hex_93.hex_66.Thm_Formalism_MainNotions_linkGLOBAL
import Theorems.hex_6e.hex_79.Thm_Formalism_MainNotions_product_first_zeroth_parts_AdmF_of
import Theorems.hex_83.hex_c3.Thm_P2M_Formalism_MainNotions_Lnk_frameRealF_of___b4d0c72e22dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cabs CH C0 eL C3 crystallineComparison C22 : ℝ)
    (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (heL : 0 ≤ eL) (hC0 : 1 ≤ C0)

    (s59 : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i))
    (s22 : TaylorLogMetric.StatementFamilyConstant Fm C22) (s23 : flipTwoThree.KudlaFamilyStatement Fm) (s24 : StandardLattice.KudlaFamilyStatement Fm C3) (s10 : product_first_zeroth_parts.KudlaFamilyStatement Fm crystallineComparison)

    (provedFourF : LocalQuadraticParts.SlopeLemmaFamily Fm) (provedFiveF : LocalQuadraticParts.SlopeLossFamily Fm eL) (hF3 : StandardLattice.FamilyTheoremThreeAdmitted Fm)

    (tVol : StandardLattice.TiesF Fm)
    (tOm : ∀ x (i : Fm.Ix x), ∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ))
    (tFree : ∀ x (i : Fm.Ix x), ThFree (Fm.D x i))
    (tTh : ∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C22)
    (t7 : flipTwoThree.admF7 Fm) (tSet : SettingEventually Fm)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))
    (t10 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    Fm.CoverAll → TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 Cabs eL := by
  intro hCov hTu _ hCh hIn
  have hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps := by
    obtain ⟨C5, c6, Cb, -, -, -, -, -, -, cQD, -, -, -⟩ := hCh
    exact dl_of_chosen Fm C5 cQD
  obtain ⟨C₅, h59a⟩ := UnusedSlot33.field_lemmas_except_seven
  have h59 : UnusedSlot33.ConclusionOnFamily Fm 100 C₅ := fun x hx i => by
    obtain ⟨p1, p2, p3, p4, p5, p5c, p6, p8⟩ := h59a (Fm.D x i) (Fm.L x i).sc
    exact ⟨p1, p2, p3, p4, p5, p5c, p6, s59 x hx i, p8⟩
  have h24 := s24 ⟨hF3, StandardLattice.column_lemma_family_of_definite Fm 100 C₅ h59 (fun _ _ => gram0Def _)⟩ tVol
  have h244 : StandardLattice.FamilyPartFour Fm C3 := h24.2.2.2.2.2.1
  have h22 : TaylorLogMetric.ConclusionOnFamily Fm C22 := s22 (TaylorLogMetric.AdmF_of Fm (fun x i => UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _))
  have h4p : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev :=
    fun x hx i => (h244 x hx i).2.2.2.1
  have h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison := s10 (product_first_zeroth_parts.AdmF_of Fm C22 100 C₅ h22 h59 h4p t10)
  have hNF : NuFullF Fm := nuFullF_of Fm (nuCommensF_of Fm crystallineComparison h10 tSet)
  have hRank : J.MuRank Fm := muRank_of_chosen Fm crystallineComparison (by linarith) hCh hNF h10 tSet
  have hRR : RRRankF Fm := by
    obtain ⟨C5, c6, Cb, -, -, -, -, -, -, -, -, cPr, -⟩ := hCh
    obtain ⟨-, lS, lI, lD, -⟩ := hIn
    exact rrRankF_of Fm Cabs CH C0 (by linarith) lS cPr lI lD
  have h245 : StandardLattice.PartFiveFamilyBounds Fm := h24.2.2.2.2.2.2.2
  have hCount : CountF Fm := countF_fam Fm h245
  have h23 := s23 ⟨flipTwoThree.theta_norm_family_of_linked Fm C22 h22 tOm, flipTwoThree.theta_condition_family_of_linked Fm C22 tFree tTh,
    flipTwoThree.stabiliser_family_of_column_lemma Fm 100 C₅ h59 h4p,
    flipTwoThree.injectivity_family_of_theorem Fm crystallineComparison h10 tSet, flipTwoThree.norm_bound_family_of_theorem Fm crystallineComparison h10 tSet, t7⟩
  have hSM : SlopesMF Fm := flipTwoThree.slopesMF_of_count_fam Fm h23.2.2.2.2.1 h23.2.2.2.2.2.1 hCount hDl tCV
  exact linkGLOBAL Fm Cabs CH C0 eL hCabs hCH.le heL hCount hSM
    (fun _ _ => slopes_family_of_division_side Fm provedFourF (ioNonnegF Fm)) hNF hRank hRR
    (fun cPr cCo lS lI lD => frameF_of Fm CH C0 hCH hC0
      (frameRealF_of'' Fm Cabs CH C0 hCH.le lD lI lS cPr hNF hRank hTu (ramRankF_of Fm crystallineComparison h10 tSet)
        (matKF_of Fm Cabs CH C0 (by linarith) lS cPr lD)) (latF Fm lD hNF hRank hRR) cPr cCo hNF)
    (fun _ _ _ _ _ => losses_family_of_division_side Fm eL provedFiveF (askIsF Fm)) (charF Fm) hCov hCh hIn
end Formalism.MainNotions
