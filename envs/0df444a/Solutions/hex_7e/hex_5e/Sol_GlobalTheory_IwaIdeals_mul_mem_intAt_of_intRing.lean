-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.mul_mem_intAt_of_intRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:00:56.314338+00:00
-- url     : https://prove2.me/submissions/de6bfa80-0774-4d22-be17-58b7ac10f588

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_f0.hex_5c.Thm_GlobalTheory_IwaIdeals_mem_intAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {P : Pl D → Prop} {a b : AE D} (ha : a ∈ GlobalTheory.RamLine.intRing D) (hb : b ∈ intAt D P) :
    a * b ∈ intAt D P :=
  mem_intAt_iff.2 ⟨Ideal.mul_mem_left _ _ (mem_intAt_iff.1 hb).1, mul_mem ha (mem_intAt_iff.1 hb).2⟩
end GlobalTheory.IwaIdeals
