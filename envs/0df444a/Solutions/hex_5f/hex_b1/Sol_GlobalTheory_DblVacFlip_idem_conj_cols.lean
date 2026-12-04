-- Prove2me | solution 1 for GlobalTheory.DblVacFlip.idem_conj_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:53.241561+00:00
-- url     : https://prove2.me/submissions/cdb0a7db-fd8b-401d-a9a0-5a9640e8c637

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacFlip
open GlobalTheory.DblVac
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.DblVacFlip
theorem _root_.solution {e : R} (he : e * e = e) (N Q : Matrix ι ι A) (D Ac : Matrix ι κ A) (T : Matrix κ κ A)
    (hND : N ⬝ₘ D = Ac) (hNA : N ⬝ₘ Ac = D) (hQ : (1 - e) • Q = (1 - e) • (1 : Matrix ι ι A))
    (hQA : Q ⬝ₘ Ac = Ac ⬝ₘ T) :
    (((1 - e) • (1 : Matrix ι ι A) + e • N) * Q * ((1 - e) • (1 : Matrix ι ι A) + e • N)) ⬝ₘ D =
      D ⬝ₘ ((1 - e) • (1 : Matrix κ κ A) + e • T) := by
  have hQD : (1 - e) • (Q ⬝ₘ D) = (1 - e) • D := by
    rw [← Matrix.smul_mul, hQ, Matrix.smul_mul, Matrix.one_mul]
  rw [idem_sandwich he, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hQD,
    Matrix.mul_assoc, Matrix.mul_assoc, hND, hQA, ← Matrix.mul_assoc, hNA, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one]
end GlobalTheory.DblVacFlip
