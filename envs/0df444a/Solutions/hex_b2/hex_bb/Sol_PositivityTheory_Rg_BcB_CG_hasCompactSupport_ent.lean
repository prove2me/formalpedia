-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.hasCompactSupport_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:14.06123+00:00
-- url     : https://prove2.me/submissions/54de052f-f82e-42cc-8d7c-3167d28df51c

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_38.hex_bf.Thm_PositivityTheory_Rg_BcB_CG_ent_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
variable {M : KMod n}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {X : Type} [TopologicalSpace X] {f : X → (M.V →L[ℂ] M.V)} (hf : HasCompactSupport f)
    (i j : Ix M) : HasCompactSupport fun x => ent M (f x) i j :=
  hf.comp_left (g := fun A => ent M A i j) (ent_zero M i j)
end PositivityTheory.Rg.BcB.CG
