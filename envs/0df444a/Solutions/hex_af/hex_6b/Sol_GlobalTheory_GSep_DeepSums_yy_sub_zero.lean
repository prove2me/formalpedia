-- Prove2me | solution 1 for GlobalTheory.GSep.DeepSums.yy_sub_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T04:32:32.584376+00:00
-- url     : https://prove2.me/submissions/e073bdc1-454a-4d0e-be3b-17b1e02f789e

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTowerBaseChangeThetaMemberStatement
import Definitions.hex_c9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelPreservingLatticeIsoOfMembersStatement
import Definitions.hex_e9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperModelDividingLabelAndShiftsPreservedStatement
import Definitions.hex_ba.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureExtensionTowerMemberStatement
import Definitions.hex_e0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMemberInjectiveEvaluationStatement
import Definitions.hex_4c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeeperPointIntegralClosureStalkStatement
import Definitions.hex_7b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassSumFunctionsThetaMembersStatement
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_60.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsIntegralTermsUnitShiftStatement
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelStalkNormalNoetherianFractionRingStatement
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassSumOfAdicSumUnitSmulTerms
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocal
import Definitions.hex_25.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAutomorphismCongrOneModDetEqOne
import Definitions.hex_5a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGaloisFractionRingOfIsFractionRing
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVector
import Definitions.hex_89.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemClassSumsUnboundedLevelsOneInde
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_df.hex_7c.Thm_GlobalTheory_T_thetaLabels_surjective_hom_lattice_mod_level
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.DeepSums
variable {I : Type} {X₁ : GSet} {z₁ : X₁.M.Z} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)}
  {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {ev : X₁.M.Z.presheaf.stalk z₁ →+* V}
  {X : Type} [AddCommGroup X] {t : X → V} {δ : I → X → X}
namespace GlobalTheory.GSep.DeepSums
theorem _root_.solution (𝔪 : GMem X₁ z₁ act V ev X t δ) {a a' : X₁.S.Gam} {κ κ' : X} (h : 𝔪.YY a κ)
    (h' : 𝔪.YY a' κ') (hc : CongMod (X₁.S.r * X₁.S.N) κ κ') : 𝔪.YY (a - a') 0 := by
  obtain ⟨h1, -, h3, h4⟩ := GlobalTheory.T.thetaLabels_surjective_hom_lattice_mod_level I X₁ z₁ act V ev X t δ 𝔪
  obtain ⟨mu, hmu⟩ := h1 (a - a')
  have hs := h4 _ _ _ _ hmu h'
  rw [sub_add_cancel] at hs
  have hc2 := (h3 a κ (mu + κ') h).1 hs
  refine (h3 _ mu 0 hmu).2 ?_
  obtain ⟨w1, hw1⟩ := hc2
  obtain ⟨w2, hw2⟩ := hc
  refine ⟨-(w1 + w2), ?_⟩
  have e : mu = (X₁.S.r * X₁.S.N) • w1 + (X₁.S.r * X₁.S.N) • w2 := by
    have h5 : mu = mu + κ' - κ' := by abel
    rw [h5, hw1, hw2]
    abel
  rw [e, smul_neg, smul_add]
  abel
end GlobalTheory.GSep.DeepSums
