-- Prove2me | solution 2 for GlobalTheory.MiTop.CenIsom.ram_rtr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:57.866145+00:00
-- url     : https://prove2.me/submissions/bc9ea437-6f6c-4b48-abdb-6ed482e41695

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdFormsOfEquivariant
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColsSharpDictionary
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRationalPointsStabiliserFrame
import Definitions.hex_19.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralFiniteAdeleIsoCommutesWithConjugation
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RtrMemOfNorm
import Theorems.hex_a7.hex_32.Thm_GlobalTheory_MiTop_CenIsom_rtr_comm
import Theorems.hex_37.hex_38.Thm_GlobalTheory_MiTop_CenIsom_exists_rtr_dia
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.CenIsom
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
namespace GlobalTheory.MiTop.CenIsom
theorem _root_.solution {F : Formalism.L2.Forms.Forms0 D u} (Tr : Transport X u F) (hK : X.LevelSubgroupCharacter) (hL : LevelMatch X Tr hK)
    (hI : ColDictInto X Tr hK) (hB : ColDictBij X Tr hK) (δ : Hfin X u) (hδ : ∀ k : Hfin X u, δ * k = k * δ)
    (T S : Cu X u hK) (hS : S.1 = rtr X δ T.1) (hT : colDictL X Tr hK T ∈ (D.mem u).A.Mram) :
    colDictL X Tr hK S ∈ (D.mem u).A.Mram := by
  refine ⟨hI S, (Submodule.mem_iInf _).2 fun v => ?_⟩
  have h0 : (D.mem u).A.Nm v (dictA X Tr T.1) = 0 := (Submodule.mem_iInf _).1 hT.2 v
  choose d hd using exists_rtr_dia Tr hK hL v
  have hsum : ∀ P ∈ Cu X u hK, (D.mem u).A.Nm v (dictA X Tr P) = dictA X Tr (∑ a, rtr X (d a) P) := by
    intro P hP
    rw [map_sum, Formalism.BasicNotions.ColumnsAtT.Nm, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (hd a P hP).2.symm
  have hmem : ∑ a, rtr X (d a) T.1 ∈ Cu X u hK := Submodule.sum_mem _ fun a _ => (hd a T.1 T.2).1
  have hz : (⟨_, hmem⟩ : Cu X u hK) = 0 :=
    hB.1 (((hsum T.1 T.2).symm.trans h0).trans (map_zero (colDictL X Tr hK)).symm)
  have hz' : ∑ a, rtr X (d a) T.1 = 0 := congrArg Subtype.val hz
  have e : ∑ a, rtr X (d a) S.1 = rtr X δ (∑ a, rtr X (d a) T.1) := by
    rw [map_sum, hS]
    exact Finset.sum_congr rfl fun a _ => rtr_comm (hδ (d a)) T.1
  show (D.mem u).A.Nm v (dictA X Tr S.1) = 0
  rw [hsum S.1 S.2, e, hz', map_zero, map_zero]
end GlobalTheory.MiTop.CenIsom
