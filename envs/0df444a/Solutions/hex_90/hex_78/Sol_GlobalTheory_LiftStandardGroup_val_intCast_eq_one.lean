-- Prove2me | solution 1 for GlobalTheory.LiftStandardGroup.val_intCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:56:49.748376+00:00
-- url     : https://prove2.me/submissions/e82627ed-beea-4d95-84c3-1d74480d92d3

import Mathlib
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_a8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivOutsideLoc
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_fa.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceWPlGw
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOutsideListProd
import Theorems.hex_3a.hex_11.Thm_GlobalTheory_LiftStandardGroup_val_intCast_le_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_9a.hex_71.Thm_P2M_Formalism_BasicNotions_Examples__LB_val_intCast_le_one_76c256b9728d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.CenFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LiftStandardGroup
open ReciprocityTheory.Aut
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LiftStandardGroup
theorem _root_.solution (s : SplitPlace L) {p : ℕ} [Fact p.Prime]
    (hp : Valued.v ((p : s.v.adicCompletion (maximalRealSubfield L))) < 1) (m : ℤ) (hm : (m : ZMod p) ≠ 0) :
    Valued.v ((m : s.v.adicCompletion (maximalRealSubfield L))) = 1 := by
  set u : ℤ := (((m : ZMod p)⁻¹).val : ℤ) with hu
  have h1 : (((m * u - 1 : ℤ)) : ZMod p) = 0 := by
    rw [hu]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hm, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  have e : ((m : s.v.adicCompletion (maximalRealSubfield L)) * (u : s.v.adicCompletion (maximalRealSubfield L))) =
      1 + (p : s.v.adicCompletion (maximalRealSubfield L)) * (c : s.v.adicCompletion (maximalRealSubfield L)) := by
    have : (m * u : ℤ) = 1 + (p : ℤ) * c := by linarith
    exact_mod_cast this
  have h2 : Valued.v ((p : s.v.adicCompletion (maximalRealSubfield L)) * (c : s.v.adicCompletion (maximalRealSubfield L))) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hp (val_intCast_le_one s c)
  have h3 : Valued.v ((m : s.v.adicCompletion (maximalRealSubfield L)) * (u : s.v.adicCompletion (maximalRealSubfield L))) = 1 := by
    rw [e]
    exact Valuation.map_one_add_of_lt _ h2
  apply le_antisymm (val_intCast_le_one s m)
  by_contra hlt
  push_neg at hlt
  have h4 := mul_lt_one_of_lt_of_le hlt (val_intCast_le_one s u)
  rw [← map_mul, h3] at h4
  exact lt_irrefl _ h4
end GlobalTheory.LiftStandardGroup
