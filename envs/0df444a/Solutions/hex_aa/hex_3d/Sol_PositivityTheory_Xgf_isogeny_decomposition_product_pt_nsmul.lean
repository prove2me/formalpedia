-- Prove2me | solution 1 for PositivityTheory.Xgf.isogeny_decomposition_product.pt_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:24:34.691537+00:00
-- url     : https://prove2.me/submissions/bb2fad82-26b8-4c4f-8c1b-9d7da702a98c

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_81.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMapStatement
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
import Theorems.hex_a3.hex_dc.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_pt_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product
variable {S : Scheme.{0}} {R : Type} [CommRing R]
namespace PositivityTheory.Xgf.isogeny_decomposition_product
theorem _root_.solution {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {E : Type} [AddCommGroup E] [Module R E]
    (M : LieModel G x E) (e : E) : ∀ N : ℕ, M.pt (N • e) = M.pt e ^ N
  | 0 => by rw [zero_smul, pt_zero, pow_zero]
  | N + 1 => by rw [succ_nsmul, M.add, solution M e N, pow_succ]
end PositivityTheory.Xgf.isogeny_decomposition_product
