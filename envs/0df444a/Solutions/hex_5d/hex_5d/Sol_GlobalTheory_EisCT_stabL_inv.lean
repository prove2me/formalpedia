-- Prove2me | solution 1 for GlobalTheory.EisCT.stabL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:54:47.009356+00:00
-- url     : https://prove2.me/submissions/bafb98a3-960e-440c-ba45-b3c4e65472f3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineSumUnipotentInvariant
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.EisCT
theorem _root_.solution {x : Matrix (Fin n) (Fin 1) E} {g : GAd σ J} (hg : StabL σ J x g) : StabL σ J x g⁻¹ := by
  obtain ⟨l, hl⟩ := hg
  refine ⟨l⁻¹, ?_⟩
  rw [map_inv]
  conv_lhs => rw [show adMat F x = (↑l⁻¹ : AF F ⊗[F] E) • ((matHom _ σ J g).1 * adMat F x) by
    rw [hl, smul_smul, Units.inv_mul, one_smul]]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
end GlobalTheory.EisCT
