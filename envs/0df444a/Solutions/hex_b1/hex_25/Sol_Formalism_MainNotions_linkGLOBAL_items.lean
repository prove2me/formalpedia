-- Prove2me | solution 1 for Formalism.MainNotions.linkGLOBAL_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:36:05.960727+00:00
-- url     : https://prove2.me/submissions/f9c7e3d5-d479-438d-b2db-d7564f46dddd

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Theorems.hex_42.hex_d4.Thm_Formalism_MainNotions_J_lemma_five_one_of_theorem_two
import Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_lvlF_of
import Theorems.hex_1f.hex_4d.Thm_Formalism_MainNotions_nuCommensF_min
import Theorems.hex_8c.hex_c0.Thm_Formalism_MainNotions_ramRankF_min
import Theorems.hex_a5.hex_d2.Thm_Formalism_MainNotions_muRank_min
import Theorems.hex_4d.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_slope_loss_lemma_family
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_2c.hex_1e.Thm_Formalism_MainNotions_GlobalTheoryTheory_countF_fam
import Theorems.hex_7b.hex_fa.Thm_Formalism_MainNotions_Lnk_askIsF
import Theorems.hex_77.hex_77.Thm_Formalism_MainNotions_Lnk_charF
import Theorems.hex_07.hex_5f.Thm_Formalism_MainNotions_Lnk_dl_of_chosen
import Theorems.hex_28.hex_b4.Thm_Formalism_MainNotions_Lnk_frameF_of
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_23.hex_0e.Thm_Formalism_MainNotions_Lnk_losses_family_of_division_side
import Theorems.hex_69.hex_ec.Thm_Formalism_MainNotions_Lnk_matKF_of
import Theorems.hex_84.hex_11.Thm_Formalism_MainNotions_Lnk_nuFullF_of
import Theorems.hex_c0.hex_45.Thm_Formalism_MainNotions_Lnk_rrRankF_of
import Theorems.hex_7e.hex_31.Thm_Formalism_MainNotions_Lnk_slopesNF_of
import Theorems.hex_a7.hex_61.Thm_Formalism_MainNotions_flipTwoThree_slopesMF_of_count_fam
import Theorems.hex_93.hex_66.Thm_Formalism_MainNotions_linkGLOBAL
import Theorems.hex_f8.hex_b5.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Places_placesF_min__07c72f1a1dd3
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
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
variable {eps : ℝ}
namespace Formalism.MainNotions
theorem _root_.solution (Fm : FamP eps) (Cabs CH C0 eL : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (heL : 0 ≤ eL) (hC0 : 3 ≤ C0)
    (h5 : StandardLattice.PartFiveFamilyBounds Fm) (hZ2 : flipTwoThree.ConclusionF5 Fm) (hZ3 : flipTwoThree.ConclusionF6 Fm)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))
    (hT2 : FamU Fm product_first_zeroth_parts.family_property_and) (hT5 : FamU Fm LocalLatticeBases.CongruenceLatticeLengthBound) :
    Fm.CoverAll → TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 Cabs eL := by
  intro hCov hTu _ hCh hIn
  have tSet : SettingEventually Fm := Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hTu
  have hE : J.LvlF Fm := lvlF_of Fm tSet hT2 hT5
  have hNC : NuCommensF Fm := nuCommensF_min Fm hE
  have hNF : NuFullF Fm := nuFullF_of Fm hNC
  have hCount : CountF Fm := countF_fam Fm h5
  obtain ⟨hRank, hRR, hSM⟩ : J.MuRank Fm ∧ RRRankF Fm ∧ SlopesMF Fm := by
    obtain ⟨C5', c6, Cb, -, -, -, -, -, -, cQD, -, cPr, -⟩ := hCh
    obtain ⟨-, lS, lI, lD, -⟩ := hIn
    exact ⟨muRank_min Fm (by linarith) cPr hNF hE tSet, rrRankF_of Fm Cabs CH C0 (by linarith) lS cPr lI lD,
      flipTwoThree.slopesMF_of_count_fam Fm hZ2 hZ3 hCount (dl_of_chosen Fm C5' cQD) tCV⟩
  exact linkGLOBAL Fm Cabs CH C0 eL hCabs hCH.le heL hCount hSM
    (fun lG lMu => slopesNF_of Fm
      (Formalism.L2.GlobalTheoryTheory.Places.placesF_min' Fm (J.lemma_five_one_of_theorem_two Fm hTu hE) hNC hTu hRank lG lMu)) hNF hRank hRR
    (fun cPr cCo lS lI lD => frameF_of Fm CH C0 hCH (by linarith)
      (frameRealF_of'' Fm Cabs CH C0 hCH.le lD lI lS cPr hNF hRank hTu (ramRankF_min Fm hE)
        (matKF_of Fm Cabs CH C0 (by linarith) lS cPr lD)) (latF Fm lD hNF hRank hRR) cPr cCo hNF)
    (fun Cb _ cTT cBad lG => losses_family_of_division_side Fm eL (Formalism.L2.GlobalTheoryTheory.Loss.slope_loss_lemma_family Fm Cb eL heL cTT cBad lG hCov) (askIsF Fm))
    (charF Fm) hCov hCh hIn
end Formalism.MainNotions
