-- Prove2me | solution 1 for Formalism.MainNotions.G.family_second_bound_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:11.291321+00:00
-- url     : https://prove2.me/submissions/04750d99-af28-4555-aacc-29ec46d4eb5f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_8d.hex_5b.Thm_Formalism_MainNotions_G_Nm_le_Sc
import Theorems.hex_7b.hex_81.Thm_P2M_Formalism_MainNotions_G_w___le_0707b865fb6d
import Theorems.hex_96.hex_21.Thm_P2M_Formalism_MainNotions_G_two_b__le_a_072d7adabb3a
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_38.hex_9b.Thm_Formalism_MainNotions_G_Joints_type_two_hypothesis_of_counts
import Theorems.hex_ec.hex_0a.Thm_P2M_Formalism_BasicNotions_Ranks_n_pos__21ca74dd4535


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ) (hC0 : 0 ≤ C) (hCk : C ≤ Fm.GK.kII) (hCt : C ≤ Fm.GK.tII)
    (hCL : C ≤ Fm.GK.La) (hCD : C ≤ Fm.GK.DII) (hCs : C ≤ Fm.GK.szII) (hCk' : C ≤ Fm.GK.kII')
    (h14 : tableLineDegreeFive.OrbitValuationBound Fm C) : Adm6F Fm := by
  have h14' : Ev Fm fun x i => tableLineDegreeFive.aux₃ (Fm.D x i) C := h14
  obtain ⟨x0, h⟩ := h14'.and (Ev.x1 Fm)
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨hp, hx1⟩ := h x hx i
  have P := Fm.params x hx1 i
  obtain ⟨hk, _, hSc⟩ := Nm_le_Sc P
  obtain ⟨hw1, hw2⟩ := w''_le (Fm.L x i).sc (Fm.D x i).R.n (Fm.D x i).R.n_pos'
  have hkS := P.kS_le
  have hab := two_b'_le_a (Fm.L x i).sc
  have hkSc : 5 * (Fm.L x i).Sc ≤ ((Fm.D x i).R.k : ℝ) * (Fm.L x i).Sc :=
    mul_le_mul_of_nonneg_right hk (by linarith)
  exact Joints.type_two_hypothesis_of_counts _ _ _ C hC0 hCk hCt hCL hCD hCs hCk' (by unfold cG; linarith) (by unfold cG; linarith) hp
end Formalism.MainNotions.G
