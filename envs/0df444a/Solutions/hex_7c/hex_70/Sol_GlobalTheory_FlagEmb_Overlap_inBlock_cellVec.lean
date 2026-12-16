-- Prove2me | solution 1 for GlobalTheory.FlagEmb.Overlap.inBlock_cellVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:41.360858+00:00
-- url     : https://prove2.me/submissions/c8202052-30c2-4a72-b605-3511f115bfbd

import Mathlib
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagCellOfNonvanishingLeadingMinorsStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellPointEqOfTriangularFramesStatement
import Definitions.hex_d9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RangeInterCellOpenSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.Overlap
namespace GlobalTheory.FlagEmb.Overlap
theorem _root_.solution {T : Type} {m : T → ℕ} {S : Type} [CommRing S] {ι : Type} {c c' : Let m → ι → S}
    (h : InBlock c c') (w : Pm m) (x : CellVar m → S) : InBlock c (cellVec c' w x) := fun z =>
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h ⟨z.1, w z.1 i⟩)
end GlobalTheory.FlagEmb.Overlap
