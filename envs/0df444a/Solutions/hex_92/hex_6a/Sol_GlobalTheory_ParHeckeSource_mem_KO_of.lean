-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.mem_KO_of
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:11:36.396207+00:00
-- url     : https://prove2.me/submissions/d446ab9c-2a2f-43b0-871b-812b1c8d1733

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : Type} [Fintype n] [DecidableEq n] {g : GL n k} (hg : IsIntM g.val)
    (hd : valuation k g.val.det = 1) : g ∈ KO k n := by
  classical
  let M : Matrix n n 𝒪[k] := fun i j => ⟨g.val i j, hg i j⟩
  have hM : (algebraMap 𝒪[k] k).mapMatrix M = g.val := by ext i j; rfl
  have hdet : algebraMap 𝒪[k] k M.det = g.val.det := by
    rw [RingHom.map_det, hM]
  have hu : IsUnit M.det := by
    apply (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one.2
    change valuation k (algebraMap 𝒪[k] k M.det) = 1
    rw [hdet]; exact hd
  refine ⟨Matrix.nonsingInvUnit M hu, ?_⟩
  ext i j
  change (algebraMap 𝒪[k] k) (M i j) = g.val i j
  rfl
