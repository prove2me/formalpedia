-- Prove2me | solution 1 for GlobalTheory.CoverFrameMod.ev_gw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:28.844332+00:00
-- url     : https://prove2.me/submissions/8297ac15-a00f-4f4a-b157-ccfeb004199b

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_2d.hex_c7.Thm_GlobalTheory_GeoLevel_MarkRel_div
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_fa.hex_ff.Thm_GlobalTheory_MoveValues_ev_gs
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_MoveValues_mem_iff
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameMod
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.MoveValues (cpt ev mem_iff ev_gs ev_gm)
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.CoverFrameMod
theorem _root_.solution (w : LB.Iso L' (L.pull F)) (p : Sp ℂ ⟶ X') {i : L.ι} {j : L'.ι} (hi : F (p cpt) ∈ L.U i)
    (hj : p cpt ∈ L'.U j) :
    ev (gw w p cpt i j).val =
      valAt' p ((LB.div (L.pull F) L').U ((fun _ => i), j)) (w.s ((fun _ => i), j)).val :=
  ev_gm p _ (show p cpt ∈ (L.pull F).U (fun _ => i) ⊓ L'.U j from ⟨mem_pull.2 hi, hj⟩) _
end GlobalTheory.CoverFrameMod
