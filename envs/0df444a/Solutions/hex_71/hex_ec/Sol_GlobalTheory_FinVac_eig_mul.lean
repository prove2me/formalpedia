-- Prove2me | solution 1 for GlobalTheory.FinVac.eig_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:48:18.993819+00:00
-- url     : https://prove2.me/submissions/a2446e62-4d97-4ff0-92db-2f8640e84140

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoFinitePlaceTruncationAdeleE
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_74.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory.VecInv GlobalTheory.GeoActCompare.TameConj
open GlobalTheory GlobalTheory.FinVac
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinVac
theorem _root_.solution {G H U M : Type} [Group G] [Group H] [Monoid U] [AddCommGroup M] [Module ℂ M]
    (om : G × H →* Module.End ℂ M) (χ χ' : U →* Circle) {f : M} {g g' : G} {h h' : H} {x x' y y' : U}
    (h1 : om (g, h) f = ((((χ x)⁻¹ * χ' y : Circle)) : ℂ) • f)
    (h2 : om (g', h') f = ((((χ x')⁻¹ * χ' y' : Circle)) : ℂ) • f) :
    ∀ {g₁ h₁ x₁ y₁}, g₁ = g * g' → h₁ = h * h' → x₁ = x * x' → y₁ = y * y' →
      om (g₁, h₁) f = ((((χ x₁)⁻¹ * χ' y₁ : Circle)) : ℂ) • f := by
  rintro _ _ _ _ rfl rfl rfl rfl
  rw [← Prod.mk_mul_mk, map_mul, Module.End.mul_apply, h2, map_smul, h1, smul_smul, ← Circle.coe_mul, map_mul,
    map_mul, mul_inv, mul_mul_mul_comm, mul_comm (χ x)⁻¹, mul_comm (χ' y)]
end GlobalTheory.FinVac
