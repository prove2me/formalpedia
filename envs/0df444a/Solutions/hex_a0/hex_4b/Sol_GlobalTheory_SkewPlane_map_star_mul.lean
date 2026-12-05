-- Prove2me | solution 1 for GlobalTheory.SkewPlane.map_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:41:28.807844+00:00
-- url     : https://prove2.me/submissions/1bf0a74b-bf39-42d3-b924-421c43df167d

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.SkewPlane
theorem solution {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (C : Matrix (Fin b) (Fin c) ℂ) :
    (A * C).map star = A.map star * C.map star := by
  exact Matrix.map_mul (f := starRingEnd ℂ)
