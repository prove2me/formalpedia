-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcFrameL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:08.226159+00:00
-- url     : https://prove2.me/submissions/179dd2d3-f07b-4006-8e9b-1707a870f1b8

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_c3.hex_94.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_pOfSec
import Theorems.hex_e6.hex_a3.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_secOfP
import Theorems.hex_2e.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_arcHyp_secOfN
import Theorems.hex_36.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_arcHyp_nOfSec
import Theorems.hex_b0.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_frameBasisL_of
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local
import Theorems.hex_68.hex_7e.Thm_Formalism_MainNotions_UnusedSlot80_finrank_K0_eq_one_of_le_Kur
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_57.hex_11.Thm_Formalism_MainNotions_WachCoordinates_Br_card_DelF
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_91.hex_3f.Thm_Formalism_MainNotions_WachCoordinates_Br_valRing_rec
import Theorems.hex_27.hex_61.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_card__of_df2f423a32e2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmArcA D HW F Cm) (hSC : SecCritL D HW) : ArcFrameL D HW := by
  have hFB := frameBasisL_of D HW F Cm h
  obtain ⟨-, -, h5, h9, hH, hTr, -, -⟩ := h
  intro l _ K LL hG hCA h5l
  have := neZero_finrank_max_unramified K
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hs : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  have hp : ((D.loc l).PD K).p ≠ 2 := by rw [(D.loc l).PD_p]; exact hCA.2.1
  have hK := finrank_K0_eq_one_of_le_Kur hCA.1
  have hR := ring_condition_uniformizer_polynomial D HW F h9 l K LL hCA
  have hmod : ∀ T, IsCrys ((D.loc l).PD K) T.ρ → Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters ((HW l).W K 1 LL hG) T
      ((HW l).W K 1 LL hG).π₀ := fun T hT => ((h9 l K 1 LL hG T hT hs hp).2.2 hK).2
  have hc1 := Formalism.MainNotions.LiftingTheory.gen_one_crys ((HW l).W K 1 LL hG)
  have := Formalism.MainNotions.LiftingTheory.lkd_local (D.loc l) LL
  have hΔ : IsUnit ((((HW l).W K 1 LL hG).DelF.card : ℕ) : ↥(OL LL)) :=
    cardΔ_of (W := (HW l).W K 1 LL hG) (not_isUnit_p ((HW l).W K 1 LL hG) (valRing_rec (D.loc l) LL))
      (card_DelF (W := (HW l).W K 1 LL hG) hs hp hK (h9 l K 1 LL hG _ hc1))
  have hV := valRing_rec (D.loc l) LL
  have hSCl := hSC l K LL hG hCA h5l
  refine ⟨hFB l K LL hG hCA h5l, ?_, ?_,
    ArcF.arcHyp_secOfN _ hV.1 hV.2.1 hR (hTr l K 1 LL hG) (hH l K 1 LL hG) (h5 l K 1 LL hG) hmod hΔ hSCl,
    ArcF.arcHyp_nOfSec _ hV.2.1 hR (hTr l K 1 LL hG) (hH l K 1 LL hG) hSCl, hSCl⟩
  · intro hCA' h5p A hA c _ e hje _ T hT d b sol hb
    exact ArcF.secOfP _ hV.1 hV.2.1 hR (hTr l K 1 LL hG) (hH l K 1 LL hG) hCA' h5p A hA _ e hje T hT.1
      d b sol hb
  · intro hCA' h5p A hA c _ e hje _ T hT d b sol hb
    exact ArcF.pOfSec _ hV.2.1 hR (hTr l K 1 LL hG) (hH l K 1 LL hG) hCA' h5p A hA _ e hje T hT.1
      d b sol hb
end Formalism.MainNotions.UnusedSlot80
