-- Prove2me | solution 1 for GlobalTheory.WittCompl.cT_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:41.663244+00:00
-- url     : https://prove2.me/submissions/374b6041-f76b-45d8-87ad-4ba1aa9f9f54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasis
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_WittCompl_cT_cT_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.WittCompl
variable {E : Type} [Field E]
namespace GlobalTheory.WittCompl
theorem _root_.solution {s : E →+* E} (hs : ∀ x, s (s x) = x) {n a b : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : cT s J = J) (A : Matrix (Fin n) (Fin a) E) (B : Matrix (Fin n) (Fin b) E) :
    cT s (cT s A * J * B) = cT s B * J * A := by
  rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, cT_cT_inv hs, hJ, Matrix.mul_assoc]
end GlobalTheory.WittCompl
