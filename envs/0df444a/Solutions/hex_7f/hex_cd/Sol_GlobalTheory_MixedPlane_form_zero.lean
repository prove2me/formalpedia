-- Prove2me | solution 1 for GlobalTheory.MixedPlane.form_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:56:03.724954+00:00
-- url     : https://prove2.me/submissions/fa0c9366-8234-4c39-ae5b-799c5fbb1f8a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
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
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}

theorem solution (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    v ⬝ᵥ J *ᵥ (fun i => c ((0 : Fin n → R) i)) = 0 := by
  simp [Matrix.mulVec, dotProduct]
