-- Prove2me | solution 1 for GlobalTheory.HSAmp.exists_intBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:10.914709+00:00
-- url     : https://prove2.me/submissions/752d82b9-9985-421e-b42e-fe38b8c3b228

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ad.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVolumeDensityChartProjArithStatement
import Definitions.hex_8d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminantStatement
import Definitions.hex_7d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogDetGramChangeSemiPositiveMetricStatement
import Definitions.hex_2f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaiseFirstWeightSectionsLociValuesNormsStatement
import Definitions.hex_f3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogSectionCountChangeOfMetric
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_3a.Thm_GlobalTheory_ConeSq_sum_mem
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_b7.hex_7f.Thm_GlobalTheory_PolFan_IsCone_linearIndependent
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_Toroidal_IsPartOfBasis_linearIndependent
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp
theorem _root_.solution {K : Type} [Field K] [CharZero K] (Λ : AddSubgroup K) (hΛ : Λ.FG) :
    ∃ f : Fin (Module.finrank ℤ Λ) → K, LinearIndependent ℤ f ∧ AddSubgroup.closure (Set.range f) = Λ ∧
      ∀ i, f i ∈ Λ := by
  haveI : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg Λ).2 hΛ)
  haveI : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ Λ
  refine ⟨fun i => (b i : K), ?_, le_antisymm ?_ ?_, fun i => (b i).2⟩
  · exact b.linearIndependent.map' Λ.subtype.toIntLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · exact (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => (b i).2)
  · intro x hx
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    change _ = x at h
    rw [← h, AddSubmonoidClass.coe_finsetSum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [AddSubgroupClass.coe_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (f := fun i => (b i : K)) i)) _
end GlobalTheory.HSAmp
