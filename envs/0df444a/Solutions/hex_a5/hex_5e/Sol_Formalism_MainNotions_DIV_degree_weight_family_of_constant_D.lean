-- Prove2me | solution 1 for Formalism.MainNotions.DIV.degree_weight_family_of_constant_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:47.099301+00:00
-- url     : https://prove2.me/submissions/576dd07f-7244-4b4c-a128-2836a8d4103c

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_b3.hex_c7.Thm_Formalism_MainNotions_DIV_Conj_logWeight_conj
import Theorems.hex_52.hex_89.Thm_Formalism_MainNotions_DIV_normDecompositionCond_of_jetConsequence
import Theorems.hex_37.hex_e9.Thm_Formalism_MainNotions_DIV_degree_count_bound
import Theorems.hex_74.hex_ba.Thm_Formalism_BasicNotions_D7_T_ne_g
import Theorems.hex_73.hex_42.Thm_Formalism_BasicNotions_Scale_x_pos
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b8.hex_a8.Thm_Formalism_MainNotions_WeightDegreeSizes_secondComplement_family_of_inputs
import Theorems.hex_97.hex_dc.Thm_Formalism_MainNotions_WeightDegreeSizes_x_pos
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
include XF
namespace Formalism.MainNotions.DIV
theorem _root_.solution (C1 C2 C3 CD : ℝ)
    (h : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.JetConsequence (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2 C3 ∧ LiftErrorLocal.ThetaAdjointPositiveScalar (Fm.D x i) (Fm.L x i) CD)
    (hs : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i : Fm.Ix x, ∀ j τ, 0 ≤ wj (Fm.D x i) j τ)
    (rest : ∃ Cg CT CG Cd CI x0 : ℝ, 0 ≤ Cg ∧ ∀ x, x0 ≤ x → ∀ i : Fm.Ix x,
      WeightDegreeSizes.TypePrimeSizeBound (Fm.D x i) (Fm.L x i) Fm.cX.err (max C3 0 + 2 * max CD 0) Cg ∧
      WeightDegreeSizes.LevelPrimeBudget (Fm.D x i) (Fm.L x i) CT ∧ WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) CG ∧
      WeightDegreeSizes.DiscriminantOffsetBound (Fm.D x i) (Fm.L x i) Cd ∧ WeightDegreeSizes.InertPrimeLossBound (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err CI) :
    ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.adm11 (Fm.D x i) (Fm.L x i) C := by
  obtain ⟨xa, h⟩ := h
  obtain ⟨xb, hs⟩ := hs
  obtain ⟨Cg, CT, CG, Cd, CI, xc, hCg, rest⟩ := rest
  refine WeightDegreeSizes.secondComplement_family_of_inputs Fm ⟨max C3 0 + 2 * max CD 0, Cg, CT, CG, Cd, CI, max xa (max xb xc), hCg, fun x hx hx1 i => ?_⟩
  have ha : xa ≤ x := le_trans (le_max_left _ _) hx
  have hb : xb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hc' : xc ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨pC, pD⟩ := h x hx1 ha i
  obtain ⟨r2, r3, r4, r5, r6⟩ := rest x hc' i
  exact ⟨fun u i' h => (Fm.D x i).T_ne_g u i' h.symm, normDecompositionCond_of_jetConsequence _ _ C1 C2 C3 pC (Conj.logWeight_conj _),
    degree_count_bound (XF x hx1 i) _ _ C1 C2 C3 CD pC pD (Fm.ex x hx1 i).kap_def (hs x hb i) (Fm.L x i).Sc_pos.le
      (Fm.L x i).etaSz_pos.le (div_nonneg (Fm.L x i).sc.b'_pos.le (Fm.L x i).sc.x_pos.le), r2, r3, r4, r5, r6⟩
end Formalism.MainNotions.DIV
