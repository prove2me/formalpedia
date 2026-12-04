-- Prove2me | solution 1 for GlobalTheory.PosOneData.exists_leftInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:54:25.391975+00:00
-- url     : https://prove2.me/submissions/7afe3676-ef87-4399-84fd-2e3e12464381

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesselDatum A B ι)
include d
namespace GlobalTheory.PosOneData
theorem _root_.solution : ∃ L : Matrix (Fin A.rank) (Fin B.rank) (AE D), L * (frameMat B A ι).map (incA D) = 1 := by
  have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => A.nondeg.1 x fun y => by
    rw [← d.isom x y, hx, map_zero, LinearMap.zero_apply]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ι hι
  refine ⟨(frameMat A B r).map (incA D), ?_⟩
  rw [← Matrix.map_mul]
  unfold frameMat
  rw [← LinearMap.toMatrix_comp, hr, LinearMap.toMatrix_id]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end GlobalTheory.PosOneData
