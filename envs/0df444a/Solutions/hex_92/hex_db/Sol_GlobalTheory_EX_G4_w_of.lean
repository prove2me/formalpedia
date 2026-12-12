-- Prove2me | solution 1 for GlobalTheory.EX.G4.w_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:41.422344+00:00
-- url     : https://prove2.me/submissions/33976103-89db-4e53-85dc-bff9b9f2b53b

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorOfPairLift
import Definitions.hex_81.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowShareRequirementClosedFormProof
import Theorems.hex_d6.hex_d7.Thm_Formalism_MainNotions_AuxBlock8_Pf_eps_pos
import Theorems.hex_16.hex_dd.Thm_Formalism_MainNotions_AuxBlock8_Pf_meanEx_of
import Theorems.hex_d4.hex_0b.Thm_Formalism_MainNotions_AuxBlock8_Pf_numMean_ev
import Theorems.hex_86.hex_35.Thm_Formalism_MainNotions_AuxBlock8_Pf_restHypI_ev
import Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_AuxBlock8_Pf_slopeEstimate_of_lemmaB_slopeLine
import Theorems.hex_83.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_weight_condition_of_mean_excess
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_0b.hex_9f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b4
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b5
import Theorems.hex_2b.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b6
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_b7.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_band_ratio_holds
import Theorems.hex_4c.hex_0f.Thm_Formalism_MainNotions_G_eventually_sizes_admitted
import Theorems.hex_30.hex_3d.Thm_Formalism_MainNotions_G_family_first_bound_of_theorem
import Theorems.hex_cb.hex_7a.Thm_Formalism_MainNotions_G_family_first_lemma
import Theorems.hex_b5.hex_19.Thm_Formalism_MainNotions_G_family_orders_bound_of_lemma
import Theorems.hex_be.hex_b9.Thm_Formalism_MainNotions_G_family_sizes_bound
import Theorems.hex_d6.hex_da.Thm_Formalism_MainNotions_G_kapIDefF
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.G4
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX.G4
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h13 : FirstTheoremAtFamily Fm) (hLa : 0 < Fm.GK.La) (hCN : CornerGLContinuity.FamilyWindowLogBound Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AuxBlock8.WeightVectorExists (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK := by
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    have := (Fm.L 0 i).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨CH, C', b0, b1, b2, b3, b4, b5, b6, hp13⟩ := h13
  obtain ⟨Cm, hCm, h8⟩ := family_first_bound_of_theorem Fm CH C' (kapIDefF Fm) b0 b1 b2 b3 b4 b5 b6 hp13
  obtain ⟨C31, -, h1⟩ := family_first_lemma Fm
  obtain ⟨x0, h⟩ := ((((h1.and (family_orders_bound_of_lemma Fm (TopChoiceBounds.family_band_ratio_holds Fm) hCN)).and
    (family_sizes_bound Fm hLa (eps / 48) (by positivity))).and h8).and (eventually_sizes_admitted Fm)).and (Ev.x1 Fm)
  obtain ⟨x2, H2⟩ := Filter.eventually_atTop.1 (AuxBlock8.Pf.numMean_ev eps Fm.GK Fm.GK_nonneg Cm hCm)
  obtain ⟨x3, H3⟩ := Filter.eventually_atTop.1 (AuxBlock8.Pf.restHypI_ev eps Fm.GK Fm.GK_nonneg Cm C31)
  refine ⟨max x0 (max x2 x3), fun x hx i => ?_⟩
  have e0 : x ≥ x0 := le_trans (le_max_left _ _) hx
  have e2 : x ≥ x2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have e3 : x ≥ x3 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨⟨⟨⟨⟨a1, a4⟩, a5⟩, a8⟩, aSz⟩, hx1⟩ := h x e0 i
  have NM := H2 x e2 (Fm.D x i) (Fm.L x i) (Fm.L_x x i hx1) (Fm.L_eps x i) aSz.1 a5
  have HI := H3 x e3 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.L_x x i hx1) (Fm.L_eps x i) aSz a5 a4 a1 NM
  exact AuxBlock8.Pf.weight_condition_of_mean_excess _ _ (AuxBlock8.Pf.meanEx_of (Fm.Gx x i) Fm.GK Fm.GK_nonneg Cm a8 NM HI a4.2.2.1
    (AuxBlock8.Pf.slopeEstimate_of_lemmaB_slopeLine (Fm.Gx x i) Fm.GK Fm.GK_nonneg Cm a8 NM HI a4.2.2.1))
end GlobalTheory.EX.G4
