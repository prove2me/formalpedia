-- Prove2me | solution 1 for GlobalTheory.SphEis.LeviLast.blk_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:49:12.398728+00:00
-- url     : https://prove2.me/submissions/af6750e1-25ac-4457-9d08-fe6505bf3970

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsLv
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumns
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquiv
import Theorems.hex_2f.hex_13.Thm_P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a
import Theorems.hex_8d.hex_dd.Thm_P2M_GlobalTheory_SphEis_LeviLast_adMat_one__833b8f3d9132
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_b1.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87
import Theorems.hex_a7.hex_30.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.LeviLast
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SphEis.LeviLast
theorem _root_.solution {k : ℕ} {P : Matrix (Fin k) (Fin n) E} {X : Matrix (Fin n) (Fin k) E} (hPX : P * X = 1) {g : GAd σ J}
    {B : Matrix (Fin k) (Fin k) (AF F ⊗[F] E)} (h : (matHom _ σ J g).1 * adMat F X = adMat F X * B) : blk P X g = B := by
  rw [blk, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← adMat_mul', hPX, adMat_one', Matrix.one_mul]
end GlobalTheory.SphEis.LeviLast
