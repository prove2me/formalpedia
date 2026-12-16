-- Prove2me | solution 1 for GlobalTheory.RefSum.NumSizes.numPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:42.990689+00:00
-- url     : https://prove2.me/submissions/c91c7c11-2747-45d7-bb54-5b34efa413c4

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSize
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_RefSum_NumSizes_numAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.NumSizes
variable {D : D7} {L : SizeData₂ D}
variable {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
namespace GlobalTheory.RefSum.NumSizes
theorem _root_.solution : NumPt := by
  refine ⟨1, one_pos, fun eps _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ _ _ => ⟨|Fm.Ct| + 20, by positivity,
    Real.exp (Real.exp 1), fun x hx hle ι p _ i _ => ?_⟩⟩⟩
  rw [← Fm.Ct_eq x ι]
  refine numAt p i (Fm.parT x hx ι) ?_
  rw [Fm.L_x x ι hx, Real.le_log_iff_exp_le, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hle)]
  · exact hle
  · exact Real.log_pos ((Real.one_lt_exp_iff.2 (Real.exp_pos 1)).trans_le hle)
end GlobalTheory.RefSum.NumSizes
