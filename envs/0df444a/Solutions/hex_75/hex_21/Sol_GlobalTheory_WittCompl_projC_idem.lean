-- Prove2me | solution 1 for GlobalTheory.WittCompl.projC_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:31.290515+00:00
-- url     : https://prove2.me/submissions/4a2ca925-6fd3-4156-9a02-ad785426dc88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasis
import Theorems.hex_d7.hex_c9.Thm_GlobalTheory_WittCompl_a_mul_projC
import Theorems.hex_0a.hex_a8.Thm_GlobalTheory_WittCompl_b_mul_projC
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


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
variable {n r : ℕ} (X Y : Matrix (Fin n) (Fin r) E) (a b : Matrix (Fin r) (Fin n) E)
namespace GlobalTheory.WittCompl
theorem _root_.solution (haX : a * X = 0) (haY : a * Y = 1) (hbX : b * X = 1) (hbY : b * Y = 0) :
    (1 - X * b - Y * a) * (1 - X * b - Y * a) = 1 - X * b - Y * a := by
  conv_lhs => rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    a_mul_projC X Y a b haX haY, b_mul_projC X Y a b hbX hbY, Matrix.mul_zero, Matrix.mul_zero, sub_zero, sub_zero]
end GlobalTheory.WittCompl
