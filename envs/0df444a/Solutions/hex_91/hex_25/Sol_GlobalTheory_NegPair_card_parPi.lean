-- Prove2me | solution 1 for GlobalTheory.NegPair.card_parPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:26:57.438194+00:00
-- url     : https://prove2.me/submissions/64d7303f-69fa-4789-b423-fb441856a1ff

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
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (i : ℕ) :
    ((GlobalTheory.Grid.grid D τ).parPi i).card ≤ D.R.m + D.R.k + i * (GlobalTheory.Grid.sLen D - 1) := by
  have hm : (GlobalTheory.Grid.grid D τ).m = D.R.m := rfl
  have hk : (GlobalTheory.Grid.grid D τ).k = D.R.k := rfl
  unfold GlobalTheory.SignedHC.GridData.parPi GlobalTheory.SignedHC.plus
  rw [hm]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h1 := (Finset.card_image_le (s := Finset.range (D.R.m + 1))
    (f := fun l => ((GlobalTheory.Grid.grid D τ).a l, decide (D.R.m - i ≤ l ∨
      Even (D.R.m - i - l))))).trans (Finset.card_range _).le
  have h2 := (Finset.card_image_le (s := (GlobalTheory.Grid.grid D τ).cloudHalf) (f := fun x => (x, true))).trans
    ((Finset.card_image_le (s := Finset.Icc 2 (GlobalTheory.Grid.grid D τ).k)).trans (Nat.card_Icc 2 _).le)
  have h3 := (Finset.card_image_le
    (s := (Finset.Icc (D.R.m - i + 1) D.R.m).biUnion (GlobalTheory.Grid.grid D τ).blockC')
    (f := fun x => (x, true))).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum
      (g := fun _ => GlobalTheory.Grid.sLen D - 1) fun l _ =>
        (Finset.card_image_le).trans (Finset.card_range _).le))
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h3
  rw [hk] at h2
  have h4 : (D.R.m + 1 - (D.R.m - i + 1)) * (GlobalTheory.Grid.sLen D - 1) ≤ i * (GlobalTheory.Grid.sLen D - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have := D.R.m_add_three_le_k
  omega
end GlobalTheory.NegPair
