-- Prove2me | solution 3 for GlobalTheory.EtC.Psi.galRes_residue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:07:15.144453+00:00
-- url     : https://prove2.me/submissions/3380f06d-9541-45b1-9263-d97ce69a83ef

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullHXApply
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsLocalRingIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Psi
open GlobalTheory.EtC.Rel
variable (O : Type) [CommRing O] [HenselianLocalRing O] (K : Type) [Field K] [Algebra O K]
  (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω]
variable {Ω}
variable {O K}
theorem solution (σ : Ω ≃ₐ[K] Ω) (x : integralClosure O Ω) :
    galRes σ (residue _ x) = residue _ (galInt O K σ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold galRes; try unfold residue; try unfold galInt; first | rfl | ring | abel | norm_num | simp_all | grind)
