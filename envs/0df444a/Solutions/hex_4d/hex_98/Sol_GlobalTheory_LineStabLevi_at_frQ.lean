-- Prove2me | solution 1 for GlobalTheory.LineStabLevi.at_frQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:06.056169+00:00
-- url     : https://prove2.me/submissions/d042ab5d-ce6f-4ff8-b40d-98b526cfdca4

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_0a.hex_2c.Thm_GlobalTheory_PlaneLeviAt_at_mul
import Theorems.hex_10.hex_fe.Thm_GlobalTheory_PlaneLeviExt_T_S
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}
namespace GlobalTheory.LineStabLevi
theorem _root_.solution {R : Type} [Zero R] (ev : AF F → R) (hu : IsUnit (PlaneLeviExt.sq hd H))
    (P : Matrix (Fin d) (Fin d) (AE F E)) (hP : At ev (P - 1)) : At ev (frQ hd H P - 1) := by
  have e : frQ hd H P - 1 = incM F (coframe hd H) * (P - 1) * incM F (frame H) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, T_S hu]; rfl
  rw [e]
  exact at_mul _ _ _ _ hP
end GlobalTheory.LineStabLevi
