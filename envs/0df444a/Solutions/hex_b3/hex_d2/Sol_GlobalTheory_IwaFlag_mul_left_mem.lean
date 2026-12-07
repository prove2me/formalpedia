-- Prove2me | solution 1 for GlobalTheory.IwaFlag.mul_left_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:35:43.087435+00:00
-- url     : https://prove2.me/submissions/b19bce80-ff3e-473b-ae50-41741b548bc7

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_c0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagStabilizerEqUnipotentTorusLeviAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaFlag
variable {D : D7}
namespace GlobalTheory.IwaFlag
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} {l m k : ℕ} (A : Matrix (Fin l) (Fin m) R)
    {M : Matrix (Fin m) (Fin k) R} (h : ∀ i j, M i j ∈ I) (i : Fin l) (j : Fin k) : (A * M) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (h x j)
end GlobalTheory.IwaFlag
