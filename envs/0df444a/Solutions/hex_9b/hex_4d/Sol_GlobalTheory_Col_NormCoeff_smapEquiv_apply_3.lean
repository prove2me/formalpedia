-- Prove2me | solution 3 for GlobalTheory.Col.NormCoeff.smapEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:32.885634+00:00
-- url     : https://prove2.me/submissions/48ca8410-420b-44f5-a526-90d9fef5ef0e

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormCoeff
variable {R : Type} [CommRing R]
theorem solution (σ : R ≃+* R) (h : PowerSeries R) : smapEquiv σ h = smap σ h := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold smapEquiv; try unfold smap; first | rfl | simp_all | ring | omega | grind | aesop)
