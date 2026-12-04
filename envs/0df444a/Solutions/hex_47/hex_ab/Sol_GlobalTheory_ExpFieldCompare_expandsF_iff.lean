-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.expandsF_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:56.658821+00:00
-- url     : https://prove2.me/submissions/784663c8-78b8-4c93-8eea-2f44ae2075f6

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_b8.hex_58.Thm_GlobalTheory_ExpFieldCompare_expandsG_iff_comb
import Theorems.hex_0c.hex_5c.Thm_GlobalTheory_ExpFieldCompare_secComb_iff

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {k : ℕ}
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (w : IndefiniteRowSideFullHecke.BaseChangeCharts.Ident U) (t : IndefiniteRowSideFullHecke.BaseChangeCharts.SecF F A k) (s : Fam D.toPre F k) :
    U.ExpandsF F k w.1 t s ↔ IndefiniteRowSideFullHecke.BaseChangeCharts.ExpandsF F U w k t s := by
  constructor
  · rintro ⟨v, h₁, h₂⟩
    obtain ⟨n, c, σ, f, e₁, rfl, e₃⟩ := (expandsG_iff_comb U F k v s).1 h₂
    exact ⟨n, c, σ, f, e₁, (secComb_iff U F w c σ t).2 h₁, e₃⟩
  · rintro ⟨n, c, σ, f, e₁, e₂, e₃⟩
    exact ⟨_, (secComb_iff U F w c σ t).1 e₂, (expandsG_iff_comb U F k _ s).2 ⟨n, c, σ, f, e₁, rfl, e₃⟩⟩
end GlobalTheory.ExpFieldCompare
