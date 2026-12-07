-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.val_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:06:28.296855+00:00
-- url     : https://prove2.me/submissions/ca8283ca-510d-4b31-a0ef-26a66dad18f7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution {x : GL (Fin 2) F} (hx : x ∈ integralGL F 2) : valuation F (x.val.det) = 1 := by 
  rw [mem_integralGL_iff] at hx
  have hd1 : x.val.det ∈ 𝒪[F] := by
    rw [Matrix.det_fin_two]
    exact sub_mem (mul_mem (hx.1 0 0) (hx.1 1 1)) (mul_mem (hx.1 0 1) (hx.1 1 0))
  have hd2 : (x⁻¹).val.det ∈ 𝒪[F] := by
    rw [Matrix.det_fin_two]
    exact sub_mem (mul_mem (hx.2 0 0) (hx.2 1 1)) (mul_mem (hx.2 0 1) (hx.2 1 0))
  have hle1 : valuation F x.val.det ≤ 1 := (Valuation.mem_integer_iff _ _).mp hd1
  have hle2 : valuation F (x⁻¹).val.det ≤ 1 := (Valuation.mem_integer_iff _ _).mp hd2
  have hmul : valuation F x.val.det * valuation F (x⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  refine le_antisymm hle1 ?_
  calc (1 : ValueGroupWithZero F) = valuation F x.val.det * valuation F (x⁻¹).val.det := hmul.symm
    _ ≤ valuation F x.val.det * 1 := by gcongr
    _ = valuation F x.val.det := mul_one _
