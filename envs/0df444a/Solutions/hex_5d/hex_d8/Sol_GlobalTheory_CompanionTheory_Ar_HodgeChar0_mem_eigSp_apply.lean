-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_eigSp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:23:21.818076+00:00
-- url     : https://prove2.me/submissions/35c11755-8fb2-49c9-afc2-e78e374f423e

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {R : Subring Ω}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution {O : Type} [CommRing O] {ρ : O →+* Module.End Ω E} {σ : O →+* Ω} {e : E}
    (he : e ∈ eigSp ρ σ) (a : O) : ρ a e = σ a • e := by
  have := (Submodule.mem_iInf _).1 he a
  simpa [sub_eq_zero] using this
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
