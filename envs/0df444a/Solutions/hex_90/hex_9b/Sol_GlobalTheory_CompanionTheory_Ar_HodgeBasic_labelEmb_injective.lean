-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeBasic.labelEmb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:24:45.427124+00:00
-- url     : https://prove2.me/submissions/83cde6f8-9ced-4467-b31e-def19f902f5b

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelHom_bijective
import Theorems.hex_bd.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_coe_labelEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeBasic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.HodgeBasic
theorem _root_.solution {H : Host E} {l : Level H} (c : Coeff l) :
    Function.Injective (labelEmb (H := H) c) := by
  intro s s' h
  refine (labelHom_bijective H).1 ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun a => ?_)
  show labelHom H s (a : E) = labelHom H s' (a : E)
  rw [← coe_labelEmb c, ← coe_labelEmb c, h]
end GlobalTheory.CompanionTheory.Ar.HodgeBasic
