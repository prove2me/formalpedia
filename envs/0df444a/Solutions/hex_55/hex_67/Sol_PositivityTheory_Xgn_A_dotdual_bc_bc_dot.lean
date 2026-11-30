-- Prove2me | solution 1 for PositivityTheory.Xgn.A_dotdual_bc.bc_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:05.836467+00:00
-- url     : https://prove2.me/submissions/32a317e8-9c63-4756-b1d6-d2602bd14295

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_dotdual_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.Xgn.A_dotdual_bc
theorem _root_.solution {C : Type} [Field C] [Algebra Ω C] {m : ℕ} (a b : Fin m → Ω) :
    bcMap Ω C (Fin m) a ⬝ᵥ bcMap Ω C (Fin m) b = algebraMap Ω C (a ⬝ᵥ b) := by
  simp [dotProduct, bcMap, map_sum]
end PositivityTheory.Xgn.A_dotdual_bc
