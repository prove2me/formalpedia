-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.SysOfStab.tp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:26:30.615602+00:00
-- url     : https://prove2.me/submissions/babc63c4-c864-4ae1-8844-58ced06a4f79

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_ea.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertHolomorphicUnnormalizedSlashOfPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Definitions.hex_b8.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FormSystemOfFinitelyManyStabilizerForms
import Theorems.hex_16.hex_72.Thm_GlobalTheory_HilbertThetaSeries_SysOfStab_pos_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_slash_cocycle
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.SysOfStab
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.SysOfStab
theorem _root_.solution {γ γ' : GL (Fin 2) F} (h : TP γ.val.det) (h' : TP γ'.val.det) : TP (γ * γ').val.det := by
  rw [← pos_iff] at h h' ⊢
  rw [map_mul]
  exact (SlashCocycle.slash_cocycle F 0 _ _ 0 h h').1
end GlobalTheory.HilbertThetaSeries.SysOfStab
