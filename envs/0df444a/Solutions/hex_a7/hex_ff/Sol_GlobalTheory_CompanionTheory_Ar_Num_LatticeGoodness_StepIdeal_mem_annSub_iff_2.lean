-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.mem_annSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:03.86478+00:00
-- url     : https://prove2.me/submissions/d16215c8-2fc2-44e8-a68c-3d137d438431

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_a5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeSummandStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Definitions.hex_b8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
theorem solution {n k : ℕ} {v : Fin n → Ω} :
    v ∈ annSub Ω n k ↔ ∀ j : Fin n, (j : ℕ) < k → v j = 0 := by 
  exact Iff.rfl
