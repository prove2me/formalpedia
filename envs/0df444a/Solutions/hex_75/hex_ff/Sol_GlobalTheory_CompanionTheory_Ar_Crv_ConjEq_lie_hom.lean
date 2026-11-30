-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.lie_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:59.123665+00:00
-- url     : https://prove2.me/submissions/b2728b5a-1c11-4b60-8650-a7145d40074d

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_29.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSplitInjectiveAndExists
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactEigenSubDegreeStatement
import Definitions.hex_05.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwistStatement
import Definitions.hex_5f.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualEigenSubDegreeTransposeStatement
import Definitions.hex_e6.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
variable {K : Type} [Field K]
variable (C : ACurve K) {p : ℕ} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (D : ConjData C p O d)
namespace GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
theorem _root_.solution (a : O) : IsHom C D.lie D.lie (Matrix.toLin' (D.ρ a)) := by
  intro i x hx
  obtain ⟨y, hy, rfl⟩ := (D.hodge.2.2.2.2 i x).1 hx
  refine (D.hodge.2.2.2.2 i _).2 ⟨D.ρH a y, D.ρH_hom a i y hy, ?_⟩
  simpa using D.ρH_fst a y
end GlobalTheory.CompanionTheory.Ar.Crv.ConjEq
