-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MoveCell.move_of_unitCrit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:23.563626+00:00
-- url     : https://prove2.me/submissions/f2e4b827-72df-4211-b116-f4bd07b8ff45

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_4c.hex_06.Thm_Formalism_L2_PairingIndexBounds_Eq_J_exists_skew
import Theorems.hex_1b.hex_26.Thm_GlobalTheory_CompanionTheory_MoveCell_det_idem
import Theorems.hex_7f.hex_a7.Thm_GlobalTheory_CompanionTheory_MoveCell_exists_Y
import Theorems.hex_71.hex_29.Thm_GlobalTheory_CompanionTheory_MoveCell_exists_common
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_CompanionTheory_MoveCell_exists_right
import Theorems.hex_7e.hex_2a.Thm_GlobalTheory_CompanionTheory_MoveCell_idem_mul
import Theorems.hex_e4.hex_99.Thm_GlobalTheory_CompanionTheory_MoveCell_rat_inj
import Theorems.hex_ef.hex_c5.Thm_GlobalTheory_CompanionTheory_MoveCell_vanish_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {p : ℕ}
theorem solution : UnitCrit → Move := by
  intro hU D p S e he g
  obtain ⟨m, Ω, inst, φ, -, hiff⟩ := hU D S e he
  have hee := idem_mul he
  obtain ⟨a, b, hab⟩ := exists_right g
  obtain ⟨δ, hδ, hδ0⟩ := Formalism.L2.PairingIndexBounds.Eq.J.exists_skew D
  let σ : D.host.E →+* D.host.E := (D.sp.cm.sig : D.host.E →+* D.host.E)
  let ι : ∀ i, D.host.E →+* Ω i := fun i => (φ i).comp (incA D)
  let c : ∀ i, Matrix (Fin p) (Fin p) (Ω i) := fun i => (cB g).map (φ i)
  let d : ∀ i, Matrix (Fin p) (Fin p) (Ω i) := fun i => (dB g).map (φ i)
  have one : ∀ i, ∃ y, IsH σ y ∧ (c i - d i * y.map (ι i)).det ≠ 0 := by
    intro i
    obtain ⟨Y, hY⟩ := exists_Y (fun t : ℚ => ι i (t : D.host.E)) (rat_inj (ι i)) (c i) (d i) (a.map (φ i)) (b.map (φ i)) (by
      have := congrArg (φ i).mapMatrix hab
      simpa [map_add, map_mul, map_one, c, d] using this)
    by_contra hno
    push Not at hno
    exact hY (vanish_all σ (ι i) hδ0 hδ (c i) (d i) hno Y)
  obtain ⟨y, hy, hall⟩ := exists_common Ω σ ι c d one
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [det_idem e hee]
  refine (hiff _).2 fun i => ?_
  have hmap : (φ i) (cB g - mm (dB g) (rat y)).det = (c i - d i * y.map (ι i)).det := by
    rw [RingHom.map_det]
    congr 1
    have : mm (dB g) (rat y) = dB g * rat y := rfl
    rw [this, map_sub, map_mul]
    rfl
  exact hmap ▸ hall i
