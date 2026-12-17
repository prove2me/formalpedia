-- Prove2me | solution 1 for GlobalTheory.CovTop.WtRun.sum_abs_wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:21:10.763978+00:00
-- url     : https://prove2.me/submissions/92a0dccb-2ff9-4f5c-bb23-eab5b9b1fc8d

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_dc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoversOfLifts
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParamCoeffSumLeAtIndex
import Theorems.hex_de.hex_bc.Thm_GlobalTheory_CovTop_WtRun_abs_wt_le
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c1.hex_db.Thm_Formalism_InvariantFactorPaths_L4_abs_wt_le
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtRun
open GlobalTheory.FlagTan (dimFlag)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable (P : WtPar Dw)
namespace GlobalTheory.CovTop.WtRun
theorem _root_.solution (ha : P.a < Dw.p + Dw.q) {j : ℕ} (hj : j ≤ P.T) (la : AllWt.Weight Dw) (w : Psi H → ℤ)
    (hu : P.u = la - GlobalTheory.FlatLine.parWt Dw w) (hw : ∀ τ, w τ = la τ ⟨P.a, ha⟩) :
    ∑ τ, ∑ i, |(P.wt j τ i : ℝ)| ≤ (((Dw.p + Dw.q : ℕ) : ℝ) + 1) * ∑ τ, ∑ i, |(la τ i : ℝ)| +
      (Fintype.card (Psi H) : ℝ) * (((Dw.p + Dw.q : ℕ) : ℝ) * (2 * |(P.c₀ : ℝ)| + 3 * ((Dw.p + Dw.q : ℕ) : ℝ) +
        4 * ((Dw.p + Dw.q : ℕ) : ℝ) * (P.T₁ : ℝ))) := by
  set K : ℝ := 2 * |(P.c₀ : ℝ)| + 3 * ((Dw.p + Dw.q : ℕ) : ℝ) + 4 * ((Dw.p + Dw.q : ℕ) : ℝ) * (P.T₁ : ℝ) with hK
  have hτ : ∀ τ, ∑ i, |(P.wt j τ i : ℝ)| ≤
      (((Dw.p + Dw.q : ℕ) : ℝ) + 1) * ∑ i, |(la τ i : ℝ)| + ((Dw.p + Dw.q : ℕ) : ℝ) * K := by
    intro τ
    have e : ∀ i, |(P.wt j τ i : ℝ)| ≤ |(la τ i : ℝ)| + |(la τ ⟨P.a, ha⟩ : ℝ)| + K := fun i => by
      have h := abs_wt_le P ha hj la w hu τ i
      rw [hw τ, sub_self, abs_zero, add_zero] at h
      have h' : ((|P.wt j τ i| : ℤ) : ℝ) ≤ ((|la τ i| + |la τ ⟨P.a, ha⟩| + 2 * |P.c₀| + 3 * ((Dw.p + Dw.q : ℕ) : ℤ) +
          4 * ((Dw.p + Dw.q : ℕ) : ℤ) * P.T₁ : ℤ) : ℝ) := by exact_mod_cast h
      rw [hK]; push_cast at h' ⊢; linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hs
    have hl : |(la τ ⟨P.a, ha⟩ : ℝ)| ≤ ∑ i, |(la τ i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(la τ i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have hN : (0 : ℝ) ≤ ((Dw.p + Dw.q : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hs hl ⊢
    nlinarith
  calc ∑ τ, ∑ i, |(P.wt j τ i : ℝ)|
      ≤ ∑ τ, ((((Dw.p + Dw.q : ℕ) : ℝ) + 1) * ∑ i, |(la τ i : ℝ)| + ((Dw.p + Dw.q : ℕ) : ℝ) * K) :=
        Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end GlobalTheory.CovTop.WtRun
