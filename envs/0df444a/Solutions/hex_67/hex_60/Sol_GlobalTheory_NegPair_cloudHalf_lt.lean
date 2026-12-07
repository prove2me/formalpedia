-- Prove2me | solution 1 for GlobalTheory.NegPair.cloudHalf_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:24:06.127825+00:00
-- url     : https://prove2.me/submissions/5afcf4af-6639-4a9f-a0dc-8b5cb8384475

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0d.hex_2f.Thm_GlobalTheory_Chain_ItPairCompare_v_anti
import Theorems.hex_54.hex_de.Thm_GlobalTheory_SignedHC_GridData_a_m
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.NegPair
open GlobalTheory.Grid
namespace GlobalTheory.NegPair
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) {y : ℚ} (hy : y ∈ (GlobalTheory.Grid.grid D τ).cloudHalf) :
    y + (GlobalTheory.Grid.gap D : ℚ) + 1 ≤ (GlobalTheory.Grid.grid D τ).a D.R.m := by
  obtain ⟨i', h2, hk, rfl⟩ := GlobalTheory.SignedHC.GridData.mem_cloudHalf.1 hy
  have hv : (GlobalTheory.Grid.grid D τ).v i' ≤ (GlobalTheory.Grid.grid D τ).v 2 := by
    rcases eq_or_lt_of_le h2 with h | h
    · subst h; exact le_rfl
    · exact ((GlobalTheory.Grid.grid D τ).v_anti 2 i' le_rfl h hk).le
  have ha := (GlobalTheory.Grid.grid D τ).a_m
  have hv' : ((GlobalTheory.Grid.grid D τ).v i' : ℚ) ≤ (GlobalTheory.Grid.grid D τ).v 2 := by exact_mod_cast hv
  unfold GlobalTheory.SignedHC.GridData.vHalf
  change _ ≤ (GlobalTheory.Grid.grid D τ).a (GlobalTheory.Grid.grid D τ).m
  rw [ha]
  change _ ≤ _ + ((GlobalTheory.Grid.gap D : ℕ) : ℚ) + _
  linarith
end GlobalTheory.NegPair
