-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RmCharacter.wden_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:54:10.905716+00:00
-- url     : https://prove2.me/submissions/5f64b4a6-3fa5-4ccf-af04-d7ddf9ac5afb

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmCharacter
open ReciprocityTheory.ChartRestriction.TR.Weyl PositivityTheory.RgBcC
namespace GlobalTheory.CompanionTheory.RmCharacter
theorem _root_.solution {n : ℕ} {t : Fin n → ℂ} (ht : Function.Injective t) : wden n t ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_
  split_ifs with h
  · exact sub_ne_zero.2 fun e => h.ne (ht e)
  · exact one_ne_zero
end GlobalTheory.CompanionTheory.RmCharacter
