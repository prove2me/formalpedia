-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.CLinear.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:06.092948+00:00
-- url     : https://prove2.me/submissions/8b592986-9acb-4af2-bf1d-6cc93f4bc908

import Mathlib
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
namespace CLinear
theorem _root_.solution {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) {F : D'.P.A ⟶ D'.P.A}
    {f : D.P.A ⟶ D.P.A} {A : D'.X → D'.X} {a : D.X → D.X} (hF : DiagOnB p F f)
    (hA : DiagOnX p A a) (h : CLinear D f a) : CLinear D' F A := by
  intro x
  apply p.pw.lim.hom_ext
  rintro ⟨i⟩
  change D'.c (A x) ≫ p.pw.pr i = (D'.c x ≫ F) ≫ p.pw.pr i
  rw [p.c_pr, hA x i, h, Category.assoc, hF i, ← Category.assoc, p.c_pr]
end CLinear
end GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
