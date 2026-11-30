-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.gamma_lemma_of_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:50.547258+00:00
-- url     : https://prove2.me/submissions/139495b8-7acf-4272-a461-f04de489d094

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_fd.hex_d2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_uniformizer_unit_of_binomial_ring
import Theorems.hex_ca.hex_b1.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_OL_complete_max
import Theorems.hex_da.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_mem_max
import Theorems.hex_06.hex_ab.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_ne_zero
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local
import Theorems.hex_63.hex_43.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_structure_of
import Theorems.hex_a8.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_levg_charZero
import Theorems.hex_2a.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_levg_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 400000
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) :
    ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], Formalism.MainNotions.N.Pv.LocalLengthBound.WachGammaDerivation ((HW l).W K 1 LL hg) := by
  intro l _ K LL hg _
  have h9W : Formalism.MainNotions.DeltaInvariantLattices.P9W ((HW l).W K 1 LL hg) := h9 l K 1 LL hg
  refine fun d T₁ T₂ F' b S η m hset => ?_
  have hCA : Formalism.MainNotions.LiftingTheory.CaseA ((HW l).W K 1 LL hg) := hset.1
  have hT₂ : IsCrys ((D.loc l).PD K) T₂.ρ := hset.2.2.2.2.2.1.2.1
  have hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP ((HW l).W K 1 LL hg) :=
    (Formalism.MainNotions.LiftingTheory.frame_p9A ((HW l).W K 1 LL hg) h9W hCA T₂ hT₂).1
  haveI : CharZero ↥(OL LL) := Formalism.MainNotions.UnusedSlot80.levg_charZero LL
  letI : IsLocalRing ↥(OL LL) := Formalism.MainNotions.LiftingTheory.lkd_local (D.loc l) LL
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) :=
    Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_complete_max (D.loc l) LL
  have hlm : (((((D.loc l).PD K).p : ℕ)) : ↥(OL LL)) ∈ IsLocalRing.maximalIdeal ↥(OL LL) := by
    rw [(D.loc l).PD_p K]; exact Formalism.MainNotions.CrystallineLiftingInputs.OL.l_mem_max (D.loc l) LL
  have hl0 : (((((D.loc l).PD K).p : ℕ)) : ↥(OL LL)) ≠ 0 := by
    rw [(D.loc l).PD_p K]; exact Formalism.MainNotions.CrystallineLiftingInputs.OL.l_ne_zero LL
  obtain ⟨z, hz, hz1⟩ := Formalism.MainNotions.UnusedSlot80.levg_chi (D.loc l) (HW l) K LL hg
  obtain ⟨hπU, hqU, hγg, hγq, hγp, hAq, hqc⟩ := uniformizer_unit_of_binomial_ring ((HW l).W K 1 LL hg) hlm hl0 hR z hz hz1
  exact Formalism.MainNotions.N.Pv.LocalLengthBound.gamma_structure_of ((HW l).W K 1 LL hg) h9W hπU hqU hγg hγq hγp hAq hqc d T₁ T₂ F' b S η m hset
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
