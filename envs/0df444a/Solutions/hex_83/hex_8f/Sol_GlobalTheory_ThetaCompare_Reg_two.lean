-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.Reg.two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:27.641051+00:00
-- url     : https://prove2.me/submissions/4aa9f8c1-2855-488e-b43c-f387cb439da7

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
variable {y : T.left} {J : (T.left ⟶ A.left) → L.ι}
  {w w' : ∀ (U : Type) [CommGroup U], ((T ⊗ A ⟶ A) → U) → U} {F F' : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ}
namespace GlobalTheory.ThetaCompare
namespace Reg
theorem _root_.solution {φ : Fin 2 → ((T ⊗ A).left ⟶ A.left)} {a b : ℤ} (u : LB.Gen (LB.LinComb L φ ![a, b])) (hu : u.IsGen)
    (m m' : T ⊗ A ⟶ A) (h₀ : φ 0 = m.left) (h₁ : φ 1 = m'.left) :
    Reg L y J (fun _ _ h => h m ^ a * h m' ^ b) (fun z => val u (ptSecT A z).left y J) :=
  ⟨_, _, φ, _, u, hu, fun U _ h => by rw [Fin.prod_univ_two, h₀, h₁]; rfl, fun _ => rfl⟩
end Reg
end GlobalTheory.ThetaCompare
