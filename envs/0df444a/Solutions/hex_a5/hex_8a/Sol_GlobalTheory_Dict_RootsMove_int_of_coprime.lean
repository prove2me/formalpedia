-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.int_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:18:33.374506+00:00
-- url     : https://prove2.me/submissions/da482e7f-be6f-4f31-b257-cdcc318a0787

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution {x : ℚ} {s t : ℕ} (h : s.Coprime t) {a b : ℤ} (ha : (s : ℚ) * x = a)
    (hb : (t : ℚ) * x = b) : ∃ c : ℤ, x = c := by
  refine ⟨Nat.gcdA s t * a + Nat.gcdB s t * b, ?_⟩
  have h' := Nat.gcd_eq_gcd_ab s t
  rw [h.gcd_eq_one] at h'
  have h'' : ((1 : ℤ) : ℚ) = ((s * Nat.gcdA s t + t * Nat.gcdB s t : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h'
  push_cast at h'' ⊢
  rw [← ha, ← hb]
  linear_combination x * h''
end GlobalTheory.Dict.RootsMove
