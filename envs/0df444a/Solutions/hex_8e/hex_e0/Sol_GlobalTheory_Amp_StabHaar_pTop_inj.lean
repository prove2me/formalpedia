-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.pTop_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:25.37122+00:00
-- url     : https://prove2.me/submissions/7471fb37-953c-4d92-a76e-167546437598

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_a8.hex_94.Thm_GlobalTheory_Amp_StabHaar_topL_inj
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution : Function.Injective (pTop k r j) := fun q q' h => by
  refine topL_inj ?_
  have h1 : (topL k r j q).1 = (topL k r j q').1 := Matrix.ext fun b i =>
    (Rad.pEl_ws _ _ b i).symm.trans ((congrFun (congrFun h _) _).trans (Rad.pEl_ws _ _ b i))
  refine Prod.ext h1 (Matrix.ext fun a b => ?_)
  have := (Rad.pEl_es _ _ a b).symm.trans ((congrFun (congrFun h _) _).trans (Rad.pEl_es _ _ a b))
  change (topL k r j q).2 a b - herm _ ((topL k r j q).1 b) ((topL k r j q).1 a) / 2 =
    (topL k r j q').2 a b - herm _ ((topL k r j q').1 b) ((topL k r j q').1 a) / 2 at this
  rwa [h1, sub_left_inj] at this
end GlobalTheory.Amp.StabHaar
