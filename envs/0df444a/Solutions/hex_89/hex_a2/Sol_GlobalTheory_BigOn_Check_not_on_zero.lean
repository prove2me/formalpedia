-- Prove2me | solution 1 for GlobalTheory.BigOn.Check.not_on_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:36.70081+00:00
-- url     : https://prove2.me/submissions/d5e4b85f-3682-4b5a-adc0-bdb315841d12

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_73.hex_1c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TwoRunDatumBoundUnitAtIndefinitePoint
import Theorems.hex_a5.hex_2e.Thm_GlobalTheory_BigOn_Check_err_nonneg
import Theorems.hex_8c.hex_c1.Thm_Formalism_DivisionValues_PlaceSumConjugation_lw_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8e.hex_91.Thm_Formalism_L2_Indef_Tree_lw_pos
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
namespace GlobalTheory.BigOn.Check
theorem _root_.solution (CH : ℝ) (j) (w₀) (hw : w₀ ∈ (p.S false).Tw) (he : 0 < (p.S false).err0 w₀ j)
    (hJ : ∀ w ∈ (p.S false).Tw, 0 ≤ (p.N 0 CH).J0 ((p.S false).μ w) w j) : ¬ (p.S false).ON (p.N 0 CH) := by
  intro h
  have h3 := h.2.2 j
  have e : (p.N 0 CH).E1 j = 0 := zero_mul _
  rw [e] at h3
  refine absurd h3 (not_le.2 (Finset.sum_pos' (fun w hw' => ?_) ⟨w₀, hw, ?_⟩))
  · have := (lw_pos w).le
    have := (ramw_pos w).le
    have := err_nonneg p w j
    have := hJ w hw'
    positivity
  · have := lw_pos w₀
    have := ramw_pos w₀
    have := hJ w₀ hw
    positivity
end GlobalTheory.BigOn.Check
