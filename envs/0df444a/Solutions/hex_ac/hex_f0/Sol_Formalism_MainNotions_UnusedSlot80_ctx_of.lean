-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ctx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:16.905507+00:00
-- url     : https://prove2.me/submissions/4dec4356-dad4-401b-9ce0-c01f04f70bca

import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_68.hex_7e.Thm_Formalism_MainNotions_UnusedSlot80_finrank_K0_eq_one_of_le_Kur
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_64.hex_7f.Thm_Formalism_MainNotions_UnusedSlot80_saturation_pullback_of_ring_condition
import Theorems.hex_57.hex_11.Thm_Formalism_MainNotions_WachCoordinates_Br_card_DelF
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_91.hex_3f.Thm_Formalism_MainNotions_WachCoordinates_Br_valRing_rec
import Theorems.hex_8a.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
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
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmArcA D HW F Cm) (l : ℕ) [Fact l.Prime] (K LL : FinExt l)
    (hG : Good K 1 LL) (hCA : CaseA K LL) (h5l : 5 ≤ l) :
    haveI := neZero_finrank_max_unramified K
    LevC.Ctx ((HW l).W K 1 LL hG) := by
  obtain ⟨h3, -, h5, h9, hH, hTr, -, hSat⟩ := h
  have := neZero_finrank_max_unramified K
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hCW : Formalism.MainNotions.LiftingTheory.CaseA ((HW l).W K 1 LL hG) := caseA_of_unram' (D.loc l) (HW l) hG hCA.1 hCA.2.1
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
  have h5p : 5 ≤ ((D.loc l).PD K).p := by rw [(D.loc l).PD_p]; exact h5l
  refine ⟨hCW.1, hs, hp, h5p, hR, h5 l K 1 LL hG, h3 l K 1 LL hG, hmod, hΔ, hSat l K LL hG hCA h5l,
    saturation_pullback_of_ring_condition D HW F h9 l K LL hG hCA h5l, hTr l K 1 LL hG, hH l K 1 LL hG, hV.1, hV.2.1, hV, ?_⟩
  intro h0
  have := congrArg (algebraMap (↥(OL LL)) ↥LL.1) h0
  rw [map_natCast, map_zero] at this
  exact Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero ((HW l).W K 1 LL hG) this
end Formalism.MainNotions.UnusedSlot80
