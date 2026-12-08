-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation.rightTr_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:46:39.952131+00:00
-- url     : https://prove2.me/submissions/85dc2d13-8cab-47d7-b690-a82054f01c2f

import Mathlib
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
open Polynomial
variable (O : Type) [CommRing O] (F : Type) [Field F] [Algebra O F]
variable (R : Type) [CommRing R]
variable {O F}
variable (O F)
theorem solution (r n : ℕ) (u : Matrix (Fin r) (Fin n) F) (h : GL (Fin n) F) :
    rightTr O F R r n u (QuotientGroup.mk h) = phi0 O F R r n (u * (h : Matrix (Fin n) (Fin n) F)) := by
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
