-- Prove2me | solution 3 for GlobalTheory.WeierstrassCurve.evalHom_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:40.452821+00:00
-- url     : https://prove2.me/submissions/5fb7b8fe-516b-4ec0-b896-087073d48b58

import Mathlib
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal Limits
universe u
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
variable {A B : Type*} [CommRing A] [CommRing B]
variable (ρ : R →+* A) (P : Fin 3 → A) (h : (W.map ρ).toProjective.Equation P)
theorem solution (p : MvPolynomial (Fin 3) R) :
    evalHom W ρ P h (Ideal.Quotient.mk _ p) = MvPolynomial.eval₂ ρ P p := by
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
  | (try unfold evalHom; try unfold Ideal.Quotient.mk; try unfold MvPolynomial; first | rfl | omega | ring | norm_num | simp_all | grind)
