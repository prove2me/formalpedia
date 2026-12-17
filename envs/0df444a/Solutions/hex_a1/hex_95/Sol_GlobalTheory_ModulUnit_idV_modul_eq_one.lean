-- Prove2me | solution 1 for GlobalTheory.ModulUnit.idV_modul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:24:27.773947+00:00
-- url     : https://prove2.me/submissions/fe6fe47a-972a-4131-93b7-893373296820

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_9c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMemLatOIff
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_12.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JZeroMulMemLatticeIff
import Definitions.hex_df.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusIdealOffS0Trivial
import Theorems.hex_f1.hex_da.Thm_GlobalTheory_ModulUnit_exists_int_mem_modul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fe.hex_04.Thm_Formalism_IndefR_Fin_tmul_eq
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_DualLat_mem_one_iff
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_FinPl_AlmostAll_smul_inv_mem
import Theorems.hex_ae.hex_ab.Thm_GlobalTheory_FinPl_AlmostAll_tmul_eq
import Theorems.hex_73.hex_0c.Thm_GlobalTheory_IdVGen_smul_inv_mem
import Theorems.hex_b8.hex_c7.Thm_GlobalTheory_IdVGen_tmul_eq
import Theorems.hex_d9.hex_db.Thm_GlobalTheory_IdealTransport_mem_one_iff
import Theorems.hex_83.hex_93.Thm_GlobalTheory_LatAlmostStd_tmul_eq
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_SeamSelfDual_mem_one_iff
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SeeSaw_idV_mono
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_95.hex_af.Thm_GlobalTheory_UnRep_ClassFin_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
namespace GlobalTheory.ModulUnit
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (sc : Consts) (v : GlobalTheory.FinPl.Pl D), v ∉ P.S0 → GlobalTheory.SeeSaw.idV ((P.modul sc : Ideal (𝓞 D.host.E)) : GlobalTheory.SeeSaw.FI D) v = GlobalTheory.SeeSaw.idV 1 v := by
  intro D T L P sc v hv
  obtain ⟨t, ht, htm⟩ := GlobalTheory.ModulUnit.exists_int_mem_modul P sc v hv
  apply le_antisymm
  · exact GlobalTheory.SeeSaw.idV_mono FractionalIdeal.coeIdeal_le_one v
  · rw [GlobalTheory.SeeSaw.idV, AddSubgroup.closure_le]
    rintro _ ⟨α, hα, hαv, a, ha, rfl⟩
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    rw [GlobalTheory.IdVGen.tmul_eq ht α]
    obtain ⟨h1, h2⟩ := GlobalTheory.IdVGen.smul_inv_mem ht hα hαv
    refine AddSubgroup.subset_closure ⟨_, h1, h2, _, ?_, rfl⟩
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) t * o, Ideal.mul_mem_right _ _ htm, by rw [map_mul]; rfl⟩
end GlobalTheory.ModulUnit
