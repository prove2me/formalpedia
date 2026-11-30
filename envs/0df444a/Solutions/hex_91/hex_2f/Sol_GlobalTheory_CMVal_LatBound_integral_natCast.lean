-- Prove2me | solution 1 for GlobalTheory.CMVal.LatBound.integral_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T17:13:02.221105+00:00
-- url     : https://prove2.me/submissions/8b5c2107-5d48-429b-9c9f-65feec3309dc

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatBound
variable {E : Type} [Field E] [NumberField E]

theorem solution (n : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    ((n : Af E)) w ∈ w.adicCompletionIntegers E := by
  have e : ((n : Af E)) w = (n : w.adicCompletion E) := by
    induction n with
    | zero => rfl
    | succ k ih => push_cast; rw [← ih]; rfl
  rw [e]
  exact natCast_mem (w.adicCompletionIntegers E) n

