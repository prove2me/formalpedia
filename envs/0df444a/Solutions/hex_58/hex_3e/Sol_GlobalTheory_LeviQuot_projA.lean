-- Prove2me | solution 1 for GlobalTheory.LeviQuot.projA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:01.328504+00:00
-- url     : https://prove2.me/submissions/8ebfb178-ef0c-461a-86cf-86ef37d3de76

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_a7.hex_41.Thm_GlobalTheory_LeviQuot_incM_mul
import Theorems.hex_22.hex_a3.Thm_GlobalTheory_LeviQuot_incM_add
import Theorems.hex_a9.hex_4f.Thm_GlobalTheory_LeviQuot_incM_one
import Theorems.hex_4c.hex_ab.Thm_GlobalTheory_LeviQuot_incM_vecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n b : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin b) E} {J₁ : Matrix (Fin b) (Fin b) E}
  {x y : Fin n → E} {K : Matrix (Fin n) (Fin n) (AE F E)} {l : (AE F E)ˣ}
namespace GlobalTheory.LeviQuot
theorem _root_.solution (S : Matrix (Fin b) (Fin n) E)
    (hP : ι * S + vecMulVec x (cvec σ J y) + vecMulVec y (cvec σ J x) = 1) :
    incM F ι * incM F S + vecMulVec (incV F x) (incV F (cvec σ J y)) +
      vecMulVec (incV F y) (incV F (cvec σ J x)) = 1 := by
  rw [← incM_mul, ← incM_vecMulVec, ← incM_vecMulVec, ← incM_add, ← incM_add, hP, incM_one]
end GlobalTheory.LeviQuot
