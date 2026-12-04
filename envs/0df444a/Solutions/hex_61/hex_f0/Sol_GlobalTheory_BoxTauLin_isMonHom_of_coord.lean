-- Prove2me | solution 1 for GlobalTheory.BoxTauLin.isMonHom_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:47.883163+00:00
-- url     : https://prove2.me/submissions/816347f7-8e3d-4aad-b545-512881b04069

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBalPow
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxTauLin
namespace GlobalTheory.BoxTauLin
theorem _root_.solution {S : Scheme.{0}} {A' A : Over S} [GrpObj A'] [GrpObj A] {n : ℕ} (p : IsPowGrp A' A n)
    (f : A ⟶ A) [IsMonHom f] (f' : A' ⟶ A') (h : ∀ i, f' ≫ p.pr i = p.pr i ≫ f) : IsMonHom f' := by
  have e : f' = powMap p f := pow_ext p fun i => by rw [h, powMap_pr]
  rw [e]
  exact powMap_isMonHom p f
end GlobalTheory.BoxTauLin
