-- Prove2me | solution 1 for Formalism.L2.DIV.RatFullPt.range_op_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:12.362126+00:00
-- url     : https://prove2.me/submissions/50aaa664-10f7-4855-af97-468a9aee30a3

import Definitions.hex_84.hex_e6.Def_Formalism_LocalToGlobal_IndefiniteRealisationChoice
import Definitions.hex_b6.hex_bf.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitivePackageFullHecke
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_9b.hex_2b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_Descent
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Definitions.hex_02.hex_bb.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_ColFacts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_90.hex_6c.Thm_Formalism_L2_SG_PackageTie_op_eq
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_84.hex_21.Thm_Formalism_MainNotions_ColumnSystems_Pf_map_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.RatFullPt
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.DIV.RatFullPt
theorem _root_.solution {n k : ℕ} {σ : K →+* ℂ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {j : (Fin n → K) →ₛₗ[σ] W} {H E : Matrix (Fin n) (Fin n) K} {op : W →ₗ[ℂ] W} (h : FormsTie σ j H E op)
    (V : Matrix (Fin n) (Fin k) K) (h1 : ∀ x, ∃ F, E.mulVec x = V.mulVec F) (h2 : ∀ F, E.mulVec (V.mulVec F) = V.mulVec F) :
    LinearMap.range op = Submodule.span ℂ (Set.range fun F : Fin k → K => j (V.mulVec F)) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← h.span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨F, hF⟩ := h1 (Pi.single i 1)
    apply Submodule.subset_span
    exact ⟨F, by rw [h.op_eq, hF]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    exact LinearMap.mem_range.mpr ⟨j (V.mulVec F), by rw [h.op_eq, h2]⟩
end Formalism.L2.DIV.RatFullPt
