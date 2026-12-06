-- Prove2me | solution 1 for GlobalTheory.BCT.StTwLevel.lev_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:18.335271+00:00
-- url     : https://prove2.me/submissions/3123f233-edf6-4a9b-860d-477754bc4d11

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Theorems.hex_b9.hex_cb.Thm_GlobalTheory_BCT_StTwLevel_congSub_le
import Theorems.hex_9a.hex_ef.Thm_GlobalTheory_PrincCong_isOpen_congSub
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_PrincCong_thL_mem_congSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTwLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.BCT.StTwLevel
theorem _root_.solution {w : Pl E} (hw : ¬ IsSplitAt w) (n k : ℕ) :
    IsLevel (thL n w) (GlobalTheory.LFun.KGL w n) (GlobalTheory.PrincCong.congSub w n k) :=
  ⟨GlobalTheory.PrincCong.isOpen_congSub w n k, fun _ hg => congSub_le hg, GlobalTheory.PrincCong.thL_mem_congSub w hw n k⟩
end GlobalTheory.BCT.StTwLevel
