-- Prove2me | solution 1 for GlobalTheory.RatGen.map_det_one_add_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:28:50.953238+00:00
-- url     : https://prove2.me/submissions/467cbdbd-13f1-4132-940b-5d81e515ebb4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Theorems.hex_e0.hex_fe.Thm_GlobalTheory_RatGen_det_one_add_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
namespace GlobalTheory.RatGen
theorem _root_.solution {R : Type} [CommRing R] (σ : R →+* R) (θ : R →+* ℂ)
    (h : ∀ z, θ (σ z) = starRingEnd ℂ (θ z)) {n : ℕ} {J S : Matrix (Fin n) (Fin n) R} (hJ : (J.map θ).PosDef)
    (hS : Sᵀ * Jᵀ + Jᵀ * S.map σ = 0) : θ (1 + S).det ≠ 0 := by
  have e2 : ((S.map σ)ᵀ).map θ = (S.map θ)ᴴ := Matrix.ext fun i j => h _
  have e4 := congrArg Matrix.transpose hS
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_zero] at e4
  have e3 : (J * S + (S.map σ)ᵀ * J).map θ = (0 : Matrix _ _ _).map θ := by rw [e4]
  rw [Matrix.map_add _ (map_add θ), Matrix.map_mul, Matrix.map_mul, e2, Matrix.map_zero _ (map_zero θ),
    add_comm] at e3
  have := det_one_add_ne_zero hJ e3
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add θ),
    Matrix.map_one _ (map_zero θ) (map_one θ)]
end GlobalTheory.RatGen
