-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.homog_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:28:29.070031+00:00
-- url     : https://prove2.me/submissions/99cf1929-1e08-4780-9679-1abe99a312e5

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
theorem _root_.solution {a b : MRing ι} {da db : K → ℕ} (ha : IsMultiHomog a da) (hb : IsMultiHomog b db) :
    IsMultiHomog (a * b) (da + db) := by
  classical
  intro m hm k
  obtain ⟨x, hx, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul a b hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Pi.add_apply, ha x hx k, hb z hz k]
end GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
