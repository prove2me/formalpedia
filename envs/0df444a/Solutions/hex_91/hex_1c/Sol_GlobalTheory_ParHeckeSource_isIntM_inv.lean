-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.isIntM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:30:21.049797+00:00
-- url     : https://prove2.me/submissions/5e3c3b80-3319-4643-a26c-a67572429833

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n k} (hM : IsIntM M)
    (hd : valuation k M.det = 1) : IsIntM M⁻¹ := fun i j => by
  let M' : Matrix n n 𝒪[k] := fun i j => ⟨M i j, hM i j⟩
  have eM : M = (algebraMap 𝒪[k] k).mapMatrix M' := rfl
  have hadj : ∀ i j, M.adjugate i j ∈ 𝒪[k] := fun i j => by
    rw [eM, ← RingHom.map_adjugate]; exact (M'.adjugate i j).2
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  show valuation k _ ≤ 1
  rw [map_mul, map_inv₀, hd, inv_one, one_mul]
  exact hadj i j
end GlobalTheory.ParHeckeSource
