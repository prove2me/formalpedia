-- Prove2me | solution 1 for Formalism.MainNotions.linkGLOBAL7_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:39.207002+00:00
-- url     : https://prove2.me/submissions/76938c27-482c-446f-9c50-bdecae885a0c

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
import Theorems.hex_38.hex_d5.Thm_Formalism_MainNotions_Lnk_linkCore
import Theorems.hex_48.hex_2c.Thm_Formalism_MainNotions_Lnk_lossF_of_7
import Theorems.hex_6f.hex_c6.Thm_Formalism_MainNotions_Lnk_size_windows_of_thick_density
import Theorems.hex_05.hex_e7.Thm_Formalism_MainNotions_Lnk_muRank_of_proviso
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_2c.hex_1e.Thm_Formalism_MainNotions_GlobalTheoryTheory_countF_fam
import Theorems.hex_2c.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_gram0Def
import Theorems.hex_77.hex_77.Thm_Formalism_MainNotions_Lnk_charF
import Theorems.hex_07.hex_5f.Thm_Formalism_MainNotions_Lnk_dl_of_chosen
import Theorems.hex_28.hex_b4.Thm_Formalism_MainNotions_Lnk_frameF_of
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_69.hex_ec.Thm_Formalism_MainNotions_Lnk_matKF_of
import Theorems.hex_ae.hex_ab.Thm_Formalism_MainNotions_Lnk_nodesF
import Theorems.hex_1e.hex_47.Thm_Formalism_MainNotions_Lnk_nuCommensF_of
import Theorems.hex_84.hex_11.Thm_Formalism_MainNotions_Lnk_nuFullF_of
import Theorems.hex_c0.hex_45.Thm_Formalism_MainNotions_Lnk_rrRankF_of
import Theorems.hex_7e.hex_31.Thm_Formalism_MainNotions_Lnk_slopesNF_of
import Theorems.hex_c9.hex_62.Thm_Formalism_MainNotions_StandardLattice_column_lemma_family_of_definite
import Theorems.hex_ae.hex_0a.Thm_Formalism_MainNotions_TaylorLogMetric_first_hypothesis_of_lifting
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_f1.hex_dd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_first_hypothesis_of_lifting
import Theorems.hex_43.hex_c6.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_61.hex_29.Thm_Formalism_MainNotions_flipTwoThree_first_hypothesis_of_lifting
import Theorems.hex_e7.hex_3f.Thm_Formalism_MainNotions_flipTwoThree_injectivity_family_of_theorem
import Theorems.hex_98.hex_db.Thm_Formalism_MainNotions_flipTwoThree_norm_bound_family_of_theorem
import Theorems.hex_a7.hex_61.Thm_Formalism_MainNotions_flipTwoThree_slopesMF_of_count_fam
import Theorems.hex_c0.hex_50.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_column_lemma
import Theorems.hex_e5.hex_cb.Thm_Formalism_MainNotions_flipTwoThree_theta_condition_family_of_linked
import Theorems.hex_14.hex_97.Thm_Formalism_MainNotions_flipTwoThree_theta_norm_family_of_linked
import Theorems.hex_16.hex_47.Thm_Formalism_MainNotions_prvF_of_familyTheorem_ties_eventualIncidenceTransport
import Theorems.hex_7d.hex_90.Thm_Formalism_MainNotions_ramRankF_of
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
variable {eps : ℝ}
namespace Formalism.MainNotions
theorem _root_.solution (Fm : FamP eps) (Cabs CH C0 C3 crystallineComparison C22 : ℝ)
    (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (hC0 : 1 ≤ C0)
    (s59 : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i))
    (s22 : TaylorLogMetric.StatementFamilyConstant Fm C22) (s23 : flipTwoThree.KudlaFamilyStatement Fm) (s24 : StandardLattice.KudlaFamilyStatement Fm C3) (s10 : product_first_zeroth_parts.KudlaFamilyStatement Fm crystallineComparison)
    (hL7 : ChosenTT Fm → ChosenBadp Fm → LinkG Fm → LossesSmallShares Fm)
    (hF3 : StandardLattice.FamilyTheoremThreeAdmitted Fm)
    (tVol : StandardLattice.TiesF Fm)
    (tOm : ∀ x (i : Fm.Ix x), ∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ))
    (tFree : ∀ x (i : Fm.Ix x), ThFree (Fm.D x i))
    (tTh : ∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C22)
    (t7 : flipTwoThree.admF7 Fm)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))
    (t10 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    TuSize Fm → LinkGLOBAL7 Fm Cabs CH C0 Cabs 0 := by
  intro hTu hCh hIn
  obtain ⟨C5, c6, hC5, hc6, cT2, cTT, cBad, cW, cQD, cTh, cPr, cCo⟩ := hCh
  obtain ⟨lG, lS, lI, lD, lMu⟩ := hIn
  have h10 := prvF_of_familyTheorem_ties_eventualIncidenceTransport Fm C3 crystallineComparison C22 s59 s22 s24 s10 hF3 tVol t10
  have tSet : SettingEventually Fm := Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hTu
  have hNF : NuFullF Fm := nuFullF_of Fm (nuCommensF_of Fm crystallineComparison h10 tSet)
  have hRank : J.MuRank Fm := muRank_of_proviso Fm crystallineComparison (by linarith) cPr hNF h10 tSet
  have hRR : RRRankF Fm := rrRankF_of Fm Cabs CH C0 (by linarith) lS cPr lI lD
  obtain ⟨C₅, h59a⟩ := UnusedSlot33.field_lemmas_except_seven
  have h59 : UnusedSlot33.ConclusionOnFamily Fm 100 C₅ := fun x hx i => by
    obtain ⟨p1, p2, p3, p4, p5, p5c, p6, p8⟩ := h59a (Fm.D x i) (Fm.L x i).sc
    exact ⟨p1, p2, p3, p4, p5, p5c, p6, s59 x hx i, p8⟩
  have h24 := s24 ⟨hF3, StandardLattice.column_lemma_family_of_definite Fm 100 C₅ h59 (fun _ _ => gram0Def _)⟩ tVol
  have h22 : TaylorLogMetric.ConclusionOnFamily Fm C22 := s22 (fun x i => TaylorLogMetric.first_hypothesis_of_lifting _ (UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _))
  have h4p : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev :=
    fun x hx i => (h24.2.2.2.2.2.1 x hx i).2.2.2.1
  have hCount : CountF Fm := countF_fam Fm h24.2.2.2.2.2.2.2
  have hDl := dl_of_chosen Fm C5 cQD
  have h23 := s23 ⟨flipTwoThree.theta_norm_family_of_linked Fm C22 h22 tOm, flipTwoThree.theta_condition_family_of_linked Fm C22 tFree tTh,
    flipTwoThree.stabiliser_family_of_column_lemma Fm 100 C₅ h59 h4p,
    flipTwoThree.injectivity_family_of_theorem Fm crystallineComparison h10 tSet, flipTwoThree.norm_bound_family_of_theorem Fm crystallineComparison h10 tSet, t7⟩
  have hSM : SlopesMF Fm := flipTwoThree.slopesMF_of_count_fam Fm h23.2.2.2.2.1 h23.2.2.2.2.2.1 hCount hDl tCV
  have hSN : SlopesNF Fm := slopesNF_of Fm (Formalism.L2.GlobalTheoryTheory.Places.placesF_of Fm crystallineComparison h10 tSet hTu hRank lG lMu)
  have hLat : LatF Fm := latF Fm lD hNF hRank hRR
  have hFr : FrameF Fm CH := frameF_of Fm CH C0 hCH hC0
    (frameRealF_of'' Fm Cabs CH C0 hCH.le lD lI lS cPr hNF hRank hTu (ramRankF_of Fm crystallineComparison h10 tSet)
      (matKF_of Fm Cabs CH C0 (by linarith) lS cPr lD)) hLat cPr cCo hNF
  exact linkCore Fm Cabs CH 0 C5 c6 hCabs hCH.le le_rfl hc6 hCount hSM hSN hLat (nodesF Fm) hFr
    (lossF_of_7 Fm (hL7 cTT cBad lG) cW) (charF Fm) (size_windows_of_thick_density Fm cT2) cTT cQD cTh lI lD
end Formalism.MainNotions
