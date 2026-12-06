-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.dualTypeVacuumScalar_div_levelScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:57.044823+00:00
-- url     : https://prove2.me/submissions/5c122485-b0ba-42e8-918d-3a6f774949c3

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_58.hex_7c.Thm_GlobalTheory_ExportSeries_DualType_finE_one
import Theorems.hex_58.hex_a3.Thm_GlobalTheory_ExportSeries_DualType_prod_allP
import Theorems.hex_39.hex_71.Thm_GlobalTheory_ExportSeries_DualType_resP_g
import Theorems.hex_f4.hex_18.Thm_GlobalTheory_ExportSeries_DualType_resP_d
import Theorems.hex_44.hex_7d.Thm_GlobalTheory_ExportSeries_DualType_resP_q
import Theorems.hex_73.hex_b8.Thm_GlobalTheory_ExportSeries_DualType_levFn_eq
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_ExportSeries_DualType_alg3
import Theorems.hex_9a.hex_ab.Thm_Formalism_L2_DIV_lev_le_parLev
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_T_det_twoDiagBlocks_properties
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
variable {B : Base S T}
open Classical
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution {ψ : Twist D Circle} (hQ : B.admitted ψ.Q) {k : GA D S}
    (hk : Lev.finE S k ∈ Formalism.L2.DIV.lev D.sp.cm S.gram B.F.βS (B.levS ψ)) :
    vacC B ψ k 1 * (srcC B ψ k hk)⁻¹ = (levFn B.F.βS (B.levS ψ) (Lev.finE S k))⁻¹ := by
  have hp := Formalism.L2.DIV.lev_le_parLev hk
  have tri : ∀ PP ∈ allP B ψ.Q, redFn B.F.βS PP (Lev.finE S k) ∈ blockTri (blk2 T.rank) := fun PP hP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact blockTri_blkOf_le _ _ (parLev_g hp h)
    · exact parLev_q hp h
  have hv : vacC B ψ k 1 = ∏ PP ∈ allP B ψ.Q, (resP B ψ PP (blkA B k PP))⁻¹ *
      (resP B ψ PP (dBlk (blk2 T.rank) 1 (redFn B.F.βS PP (Lev.finE S k))))⁻¹ := by
    unfold vacC
    refine Finset.prod_congr rfl fun PP hP => ?_
    rw [finE_one, map_one, map_one, mul_one, (GlobalTheory.T.det_twoDiagBlocks_properties _ _ _ 0 B.hr _).1 (tri PP hP), map_mul, mul_inv]
    rfl
  have hs : srcC B ψ k hk = B.G.P.chi ⟨rTup B.F.βS (B.levS ψ) (Lev.finE S k), hk.2⟩ *
      ∏ PP ∈ allP B ψ.Q, (resP B ψ PP (blkA B k PP))⁻¹ := by
    unfold srcC
    rw [prod_allP hQ, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun PP hP => by rw [resP_g hQ hP]
    congr 1
    · exact Finset.prod_congr rfl fun PP hP => by rw [resP_d hQ hP]
    · exact Finset.prod_congr rfl fun PP hP => by rw [resP_q hQ hP]
  rw [hv, hs, levFn_eq hQ hk, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  exact alg3 _ _ _
end GlobalTheory.ExportSeries.DualType
