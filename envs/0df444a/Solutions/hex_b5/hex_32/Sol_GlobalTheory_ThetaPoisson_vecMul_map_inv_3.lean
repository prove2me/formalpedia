-- Prove2me | solution 3 for GlobalTheory.ThetaPoisson.vecMul_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:45:33.449716+00:00
-- url     : https://prove2.me/submissions/081cc80f-a046-42ec-9953-f029d16b3bbb

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem solution {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (g : GL (Fin n) R) (x : Fin n → S) :
    (x ᵥ* (g : Matrix (Fin n) (Fin n) R).map ρ) ᵥ* ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map ρ = x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
