-- Prove2me | solution 1 for GlobalTheory.IwaPlace.SdComap.intAt_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:38:32.776855+00:00
-- url     : https://prove2.me/submissions/00d79d9d-9c51-4377-b077-f60b619afe54

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
import Theorems.hex_f6.hex_72.Thm_P2M_GlobalTheory_IwaPlace_SdComap_mul_mem_intAE__a0378a9f9ad0
import Theorems.hex_43.hex_65.Thm_GlobalTheory_IwaPlace_SdComap_natCast_mem_intAE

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
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SdComap
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.IwaPlace.SdComap
theorem _root_.solution {P : Pl D → Prop} {a : AE D} (n : ℕ) (ha : a ∈ intAt D P) : (n : AE D) * a ∈ intAt D P :=
  ⟨Ideal.mul_mem_left _ _ ha.1, by rw [map_mul, map_natCast]; exact mul_mem_intAE' (natCast_mem_intAE n) ha.2⟩
end GlobalTheory.IwaPlace.SdComap
