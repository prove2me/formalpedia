-- Prove2me | solution 1 for GlobalTheory.CovClose.conj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:39:45.889899+00:00
-- url     : https://prove2.me/submissions/b2d5b5dd-7b46-4628-a145-1ec6bdee9339

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsSemistable
import Definitions.hex_f5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatum
import Definitions.hex_e0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrobeniusPeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_84.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallineBreuilKisinFrameStatement
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfBreuilKisinFrameIsDeRhamStatement
import Definitions.hex_fb.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdaptedBasisThetaGaloisFixedPolesStatement
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElemCyclotomicPeriodNotRootOfUnityStatement
import Definitions.hex_88.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistableBoundedJumpsStatement
import Definitions.hex_7f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisDeRhamLatticeStatement
import Definitions.hex_8f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisAtEmbeddingStatement
import Definitions.hex_4b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHodgeTateIffDiagonalAdaptedBasisStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateOperatorPowEqSumStatement
import Definitions.hex_38.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetEqOfPowerSumsZpowEqStatement
import Definitions.hex_2b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaConjBoundedCompatibleBreuilKisinFramesStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_b8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFrameLimitLatticeBreuilKisinTowerStatement
import Definitions.hex_3a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LayerDdRBoundsStatement
import Definitions.hex_eb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamCrystallineOfLatticeReadsStatement
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableLatticeInMatrixAlgebraLayerStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePowEqAlongLatticeTowerCoverStatement
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedOfCover
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovClose
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CovClose
theorem _root_.solution {k : Type} [Field k] {a : ℕ} (W : Matrix (Fin a) (Fin a) k) (hW : IsUnit W) (d : Fin a → k) :
    (W * diagonal d * W⁻¹) * W = W * diagonal d ∧
      ∀ n : ℕ, ((W * diagonal d * W⁻¹) ^ n).trace = ∑ i, d i ^ n := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  refine ⟨by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hdet, Matrix.mul_one], fun n => ?_⟩
  have e : W⁻¹ = ((hW.unit⁻¹ : (Matrix (Fin a) (Fin a) k)ˣ) : Matrix (Fin a) (Fin a) k) := by
    rw [Matrix.coe_units_inv, IsUnit.unit_spec]
  have e2 : W * diagonal d * W⁻¹ = ((hW.unit : (Matrix (Fin a) (Fin a) k)ˣ) : Matrix (Fin a) (Fin a) k) * diagonal d *
      ((hW.unit⁻¹ : (Matrix (Fin a) (Fin a) k)ˣ) : Matrix (Fin a) (Fin a) k) := by
    rw [← e, IsUnit.unit_spec]
  rw [e2, Units.conj_pow]
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl
end GlobalTheory.CovClose
