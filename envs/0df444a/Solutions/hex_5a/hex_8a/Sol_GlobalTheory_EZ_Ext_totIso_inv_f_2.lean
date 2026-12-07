-- Prove2me | solution 2 for GlobalTheory.EZ.Ext.totIso_inv_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:59.202045+00:00
-- url     : https://prove2.me/submissions/0a7a21a4-b490-4fb8-ad60-8585f900c9fd

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
variable [K.HasTotal (ComplexShape.down ℕ)] [(ext2 K).HasTotal (ComplexShape.up ℤ)]
theorem solution (n : ℤ) : (totIso K).inv.f n = invF K n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
