-- Prove2me | solution 1 for GlobalTheory.IwaDecomp.intAt_intCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:17:02.200751+00:00
-- url     : https://prove2.me/submissions/eb403b2e-b329-4515-93e4-f75801d30385

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}
namespace GlobalTheory.IwaDecomp
theorem _root_.solution {v : Pl D} (N : ℤ) {a : AE D} (ha : a ∈ intAt D (· = v)) :
    (N : AE D) * a ∈ intAt D (· = v) :=
  ⟨Ideal.mul_mem_left _ _ ha.1, by rw [map_mul, map_intCast, ← zsmul_eq_mul]; exact zsmul_mem ha.2 N⟩
end GlobalTheory.IwaDecomp
