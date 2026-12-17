-- Prove2me | solution 1 for GlobalTheory.GramJensen.exp_neg_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:05:47.805596+00:00
-- url     : https://prove2.me/submissions/fa35bfeb-69b6-4c8c-a80f-d420ecbff500

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_aa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimultaneousDiagonalisationPosDefHermitianStatement
import Definitions.hex_6c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSumStatement
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefOfL2DefiniteStatement
import Definitions.hex_3f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantJensenChangeOfWeight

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
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GramJensen
variable {S : Type} {Y : S → Type} [∀ σ, MeasurableSpace (Y σ)] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GramJensen
theorem _root_.solution {C t : ℝ} (h : |t| ≤ C) : Real.exp (-C) ≤ Real.exp (-t) :=
  Real.exp_le_exp.2 (by linarith [le_abs_self t])
end GlobalTheory.GramJensen
