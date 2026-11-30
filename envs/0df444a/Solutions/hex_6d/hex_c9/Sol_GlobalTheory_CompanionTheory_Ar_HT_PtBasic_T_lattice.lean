-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.PtBasic.T_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:30.907257+00:00
-- url     : https://prove2.me/submissions/bd04e818-f711-4cec-98a2-d1450df29dc5

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
namespace GlobalTheory.CompanionTheory.Ar.HT.PtBasic
theorem _root_.solution : P.T.IsLattice C := by
  obtain ⟨-, hsp, hT⟩ := P.free
  refine ⟨?_, hsp⟩
  rw [hT]
  exact Submodule.fg_span (Set.finite_range _)
end GlobalTheory.CompanionTheory.Ar.HT.PtBasic
