-- Prove2me | solution 1 for GlobalTheory.ThetaSiegelRat.map_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:36.911505+00:00
-- url     : https://prove2.me/submissions/edea03c8-eb38-4f64-951d-072e51ceb730

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat
variable {K L : Type} [Field K] [CommRing L] {a b : ℕ}
namespace GlobalTheory.ThetaSiegelRat
theorem _root_.solution (f : K →+* L) (x : Matrix (Fin a) (Fin b) K) (M : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) K) :
    Matrix.fromCols (x.map f) (0 : Matrix (Fin a) (Fin b) L) * (M.map f)ᵀ = (Matrix.fromCols x (0 : Matrix (Fin a) (Fin b) K) * Mᵀ).map f := by
  rw [Matrix.map_mul, Matrix.fromCols_map, Matrix.transpose_map, Matrix.map_zero _ (map_zero f)]
end GlobalTheory.ThetaSiegelRat
