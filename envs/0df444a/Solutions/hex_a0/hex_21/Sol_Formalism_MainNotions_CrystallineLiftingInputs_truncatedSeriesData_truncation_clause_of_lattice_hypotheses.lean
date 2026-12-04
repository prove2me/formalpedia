-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.truncation_clause_of_lattice_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:37:01.950587+00:00
-- url     : https://prove2.me/submissions/fa30275b-cea4-47b8-bbb6-679528726a85

import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Definitions.hex_52.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_TruncationClauseOfLatticeHypotheses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ca.hex_b1.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_OL_complete_max
import Theorems.hex_da.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_mem_max
import Theorems.hex_55.hex_f2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_TToolAlg_holds
import Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_tTool1_of
import Theorems.hex_e3.hex_f5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_tTool2_of
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local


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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (h8 : Formalism.MainNotions.CrystallineLiftingInputs.adm8 D HW F) (h9 : Formalism.MainNotions.CrystallineLiftingInputs.adm9 D HW F) :
    Formalism.MainNotions.CrystallineLiftingInputs.adm15 D HW F Cm := by
  refine ⟨Formalism.MainNotions.CrystallineLiftingInputs.TToolAlg_holds, fun l _ K LL hg _ => ?_⟩
  have hP9W : Formalism.MainNotions.DeltaInvariantLattices.P9W ((HW l).W K 1 LL hg) := hP9 l K 1 LL hg
  have hinj : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  have hO2 : ∀ x : ↥LL.1, 0 ≤ (D.loc l).v LL x → ∃ o : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 o = x :=
    fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩
  letI : IsLocalRing ↥(OL LL) := Formalism.MainNotions.LiftingTheory.lkd_local (D.loc l) LL
  have : IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_complete_max (D.loc l) LL
  have hlm : (((((D.loc l).PD K).p : ℕ)) : ↥(OL LL)) ∈ IsLocalRing.maximalIdeal ↥(OL LL) := by
    rw [(D.loc l).PD_p K]; exact Formalism.MainNotions.CrystallineLiftingInputs.OL.l_mem_max (D.loc l) LL
  exact ⟨tTool1_of _ hinj hO2 hP9W (h8 l K 1 LL hg),
    tTool2_of _ hinj hO2 hlm hP9W (h8 l K 1 LL hg) (h9 l K 1 LL hg)⟩
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
