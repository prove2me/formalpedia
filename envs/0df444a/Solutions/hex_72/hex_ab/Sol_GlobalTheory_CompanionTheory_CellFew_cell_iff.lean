-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellFew.cell_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:02:47.742203+00:00
-- url     : https://prove2.me/submissions/e18a5970-a177-41a4-82ec-717782b1263e

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
import Theorems.hex_76.hex_4a.Thm_GlobalTheory_CompanionTheory_CellFew_det_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.CellFew
theorem _root_.solution {m : ℕ} {Ω : Fin m → Type} [∀ i, Field (Ω i)] (φ : ∀ i, AE D →+* Ω i) (e : AE D) (he2 : e * e = e)
    (hcrit : ∀ z : AE D, IsUnit (1 - e + e * z) ↔ ∀ i, φ i z ≠ 0) (M : Mx D p p) :
    IsUnit (Matrix.det ((1 - e) • (1 : Mx D p p) + e • M)) ↔ ∀ i, Matrix.det ((φ i).mapMatrix M) ≠ 0 := by
  rw [det_split e he2 M 1, Matrix.det_one, mul_one, hcrit]
  exact forall_congr' fun i => by rw [RingHom.map_det]
end GlobalTheory.CompanionTheory.CellFew
