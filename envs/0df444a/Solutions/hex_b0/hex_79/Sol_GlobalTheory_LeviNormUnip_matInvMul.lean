-- Prove2me | solution 1 for GlobalTheory.LeviNormUnip.matInvMul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:02:14.274419+00:00
-- url     : https://prove2.me/submissions/d90f8c15-a6d4-4f3d-8ac9-e523df1b61aa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_72.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotent
import Theorems.hex_33.hex_8f.Thm_GlobalTheory_LeviNormUnip_matMul
import Theorems.hex_79.hex_c3.Thm_GlobalTheory_LeviNormUnip_matOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviNormUnip
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : mat g⁻¹ * mat g = 1 := by
  rw [← matMul, inv_mul_cancel, matOne]
