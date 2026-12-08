-- Prove2me | solution 1 for GlobalTheory.LevelReduction.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:59:29.124808+00:00
-- url     : https://prove2.me/submissions/fdf5b5da-7b44-4e7e-8034-315833ea5289

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPart
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelReduction
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open Formalism.L2.DIV (oToS idS frGL St pullFr)
open Formalism.IndefR.Lev (finE swapAE EAf)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.ParahoricLift GlobalTheory.GeoActCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LevelReduction
theorem _root_.solution {O : Type} [CommRing O] (I : Ideal O) {n : ℕ} (f : (Fin n → O ⧸ I) ≃ₗ[O] (Fin n → O ⧸ I)) :
    ∃ Y : Matrix (Fin n) (Fin n) O, IsUnit (Ideal.Quotient.mk I Y.det) ∧
      ∀ x, f x = Y.map (Ideal.Quotient.mk I) *ᵥ x := by
  let g : (Fin n → O ⧸ I) ≃ₗ[O ⧸ I] (Fin n → O ⧸ I) := f.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  choose M hM using fun i j => Ideal.Quotient.mk_surjective (LinearMap.toMatrix' g.toLinearMap i j)
  have e : Matrix.map (Matrix.of M) (Ideal.Quotient.mk I) = LinearMap.toMatrix' g.toLinearMap := Matrix.ext hM
  refine ⟨Matrix.of M, ?_, fun x => ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, e, LinearMap.det_toMatrix']
    exact g.isUnit_det'
  · rw [e, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
end GlobalTheory.LevelReduction
