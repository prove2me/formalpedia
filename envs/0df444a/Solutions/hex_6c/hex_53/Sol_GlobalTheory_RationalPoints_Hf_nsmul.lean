-- Prove2me | solution 1 for GlobalTheory.RationalPoints.Hf_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:15:23.888312+00:00
-- url     : https://prove2.me/submissions/455e662c-39cd-4dcf-8acb-285cf4ab4958

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Theorems.hex_60.hex_3f.Thm_GlobalTheory_ThetaLine_Hf_eq
import Theorems.hex_3d.hex_12.Thm_GlobalTheory_ThetaLine_sq_smul_left
import Theorems.hex_19.hex_c8.Thm_GlobalTheory_ThetaLine_sq_smul_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.RationalPoints
theorem solution (D : D7) (T : TaylorLogMetric.Tor D) {a b : ℕ} (m n : ℕ) (y y' : TaylorLogMetric.VC D a b) :
    TaylorLogMetric.Hf D T (m • y) (n • y') = ((m * n : ℝ) : ℂ) * TaylorLogMetric.Hf D T y y' := by
  rw [GlobalTheory.ThetaLine.Hf_eq, GlobalTheory.ThetaLine.Hf_eq, ← Nat.cast_smul_eq_nsmul ℂ m,
    ← Nat.cast_smul_eq_nsmul ℂ n, GlobalTheory.ThetaLine.sq_smul_left, GlobalTheory.ThetaLine.sq_smul_right]
  simp only [map_natCast]
  push_cast
  ring
