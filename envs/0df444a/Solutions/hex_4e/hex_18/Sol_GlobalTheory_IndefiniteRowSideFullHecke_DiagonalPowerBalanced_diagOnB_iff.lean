-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.diagOnB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:44:55.130725+00:00
-- url     : https://prove2.me/submissions/89b67afb-adbe-435e-a3d9-030fa4887012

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
theorem _root_.solution {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (F : D'.P.A ⟶ D'.P.A)
    (f : D.P.A ⟶ D.P.A) : DiagOnB p F f ↔ F = diagB p f := by
  have hfac : ∀ i, diagB p f ≫ p.pw.pr i = p.pw.pr i ≫ f := fun i =>
    p.pw.lim.fac (Fan.mk D'.P.A (fun i => p.pw.pr i ≫ f)) ⟨i⟩
  constructor
  · intro h
    apply p.pw.lim.hom_ext
    rintro ⟨i⟩
    exact (h i).trans (hfac i).symm
  · rintro rfl
    exact hfac
end GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
