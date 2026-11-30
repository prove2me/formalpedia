-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.killed_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:11.146315+00:00
-- url     : https://prove2.me/submissions/6deecfc9-50f1-43dc-a6b3-e2da819d22f4

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalLiftOfSmooth
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreTorsionEqReductions
import Theorems.hex_f1.hex_e3.Thm_GlobalTheory_SpecialTorsion_pow_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SpecialTorsion
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ}
  [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.SpecialTorsion
theorem _root_.solution (ρ : S.Real) (a : S.Gam) : Killed ρ.P.A (S.r * S.N) (ρ.pt a).left := by
  let f : Multiplicative S.Gam →* (baseOver (Sp S.R) ⟶ ρ.P.A) :=
    MonoidHom.mk' (fun a => ρ.pt a.toAdd) fun a b => ρ.pt_add _ _
  refine (pow_eq_one_iff _ (f (Multiplicative.ofAdd a))).1 ?_
  rw [← map_pow, ← ofAdd_nsmul, show (S.r * S.N) • a = 0 from ?_, ofAdd_zero, map_one]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
end GlobalTheory.SpecialTorsion
