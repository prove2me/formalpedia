-- Prove2me | solution 1 for GlobalTheory.CoverFrameMod.val_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:08:52.554563+00:00
-- url     : https://prove2.me/submissions/c918bdcc-449e-4601-bdc5-c5a7be8dce00

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_82.hex_76.Thm_GlobalTheory_CoverFrameMod_ev_gw
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_2d.hex_c7.Thm_GlobalTheory_GeoLevel_MarkRel_div
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_fa.hex_ff.Thm_GlobalTheory_MoveValues_ev_gs
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_MoveValues_ev_gw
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
theorem _root_.solution {w : LB.Iso L' (L.pull F)} {q' : Y' ⟶ X'} {q : Y ⟶ X} {pm : Y' ⟶ Y} (hpm : pm ≫ q = q' ≫ F)
    {s' : LB.Sec (FrameLift.LOne L' q')} {s : LB.Sec (FrameLift.LOne L q)} (h : FrameLift.Rel w pm s' s)
    (pt : Sp ℂ ⟶ Y') {i : L.ι} {j : L'.ι} (hi : F ((pt ≫ q') cpt) ∈ L.U i) (hj : (pt ≫ q') cpt ∈ L'.U j) :
    valAt' (pt ≫ pm) (FrameLift.ch L q i) (s.f fun _ => i) =
      valAt' (pt ≫ q') ((LB.div (L.pull F) L').U ((fun _ => i), j)) (w.s ((fun _ => i), j)).val *
        valAt' pt (FrameLift.ch L' q' j) (s'.f fun _ => j) := by
  have m : (pt ≫ pm) cpt ∈ FrameLift.ch L q i := FrameLift.mem_ch.2 (by
    have h' : (q' ≫ F) (pt cpt) ∈ L.U i := hi
    rw [← hpm] at h'
    exact h')
  rw [← ev_gw w (pt ≫ q') hi hj, ← ev_gs (pt ≫ pm) _ m, ← ev_gs pt (FrameLift.ch L' q' j) (FrameLift.mem_ch.2 hj),
    ← map_mul]
  exact congrArg ev (h _ pt cpt i j hi hj)
end GlobalTheory.CoverFrameMod
