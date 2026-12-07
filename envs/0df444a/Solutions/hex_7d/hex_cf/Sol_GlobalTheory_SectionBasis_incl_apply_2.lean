-- Prove2me | solution 2 for GlobalTheory.SectionBasis.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:38.109688+00:00
-- url     : https://prove2.me/submissions/355fbdb0-45c8-4571-b10b-b80351246b2f

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PolyImgSuccAbove
import Definitions.hex_90.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsDvdOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SectionBasis
open MvPolynomial ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.GenericSection
open scoped TensorProduct
variable {K Ω Kl K' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Kl] [Field K'] [Algebra K Kl]
  [Algebra Kl K'] [Algebra K K'] [IsScalarTower K Kl K']
theorem solution (ω : Ω) : incl K Kl K' ω = (1 : K') ⊗ₜ[Kl] ((1 : Kl) ⊗ₜ[K] ω) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
