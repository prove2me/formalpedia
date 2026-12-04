-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__mem_idS_modul_08c1cbfbaed1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:31:13.819227+00:00
-- url     : https://prove2.me/submissions/32215011-fa70-49b3-9137-8313088d227a

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_e9.hex_8b.Thm_P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a
import Theorems.hex_ac.hex_8c.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_idS_of_v_le_c70517861152
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_FunObj_depthAt_w
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (G : GridData L sc) (s : OA D) : s ∈ idS D.host.F G.modul ↔
    ∀ w ∈ G.pl.W0, Valued.v (cpt (D := D) w s.1) ≤ WithZero.exp (-(cosExp G w : ℤ)) := by
  classical
  have h : G.modul = G.pl.S0.inf fun v => (G.pl.w v).asIdeal ^ G.pl.depth sc v :=
    (HeightOneSpectrum.inf_pow_eq_prod _ _ _ fun v hv v' hv' hne h =>
      hne ((G.pl.under_w hv).symm.trans ((congrArg _ h).trans (G.pl.under_w hv')))).symm
  have hW : ∀ w, w ∈ G.pl.W0 ↔ ∃ v ∈ G.pl.S0, G.pl.w v = w := fun w => by unfold Places.W0; convert Finset.mem_image
  refine ⟨fun hs w hw => ?_, fun hs => mem_idS_of_v_le (G.pl.modul_ne_bot sc) h fun v hv => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (hW w).1 hw
    rw [(depthAt_w G hv).1]
    exact v_le_of_mem_idS (h.le.trans (Finset.inf_le hv)) hs
  · rw [← (depthAt_w G hv).1]
    exact hs _ ((hW _).2 ⟨v, hv, rfl⟩)
end GlobalTheory.FunObj.Comparison₂
