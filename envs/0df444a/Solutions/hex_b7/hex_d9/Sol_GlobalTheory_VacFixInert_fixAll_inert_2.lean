-- Prove2me | solution 2 for GlobalTheory.VacFixInert.fixAll_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:50.371669+00:00
-- url     : https://prove2.me/submissions/9df48c42-be7a-4413-92b4-624378c87775

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Theorems.hex_e4.hex_9c.Thm_GlobalTheory_VacFixInert_parity_step
import Theorems.hex_96.hex_df.Thm_GlobalTheory_VacFixInert_r_odd
import Theorems.hex_95.hex_2d.Thm_P2M_GlobalTheory_VacFixInert_rank_Yc__14bfa991b43c
import Theorems.hex_25.hex_ef.Thm_P2M_GlobalTheory_VacFixInert_unrPl_mul_inv__1d73b65a8b8d
import Theorems.hex_dd.hex_cf.Thm_P2M_GlobalTheory_VacFixInert_unrPl_step__f475905d1a52
import Theorems.hex_38.hex_c3.Thm_GlobalTheory_VacFixInert_vacFix_of_inert
import Theorems.hex_2e.hex_7a.Thm_Formalism_L2_Theta_r_odd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacFixInert
namespace GlobalTheory.VacFixInert
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
    {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat3 D A3 Ks) (F : Face3 D A3), R.WeakCharacterisation F → ∀ t P, Good R.toRealDat t P → Formalism.DivisionValues.conjPl P = P →
    FixAll R.toRealDat t P := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F hC t P hG hP
  have hU := GlobalTheory.T.splittingCharacters_unramified_offLevels R.toRealDat F.lv2 hC.base.lev t P hG
  have hη := hU.1
  have hμ := hU.2
  have hr : Odd D.R.r := r_odd
  have ht : Odd D.R.t := D.R.t_odd
  have hm2 := D.R.two_le_m
  refine ⟨fun k hk => ?_, ?_, fun i => ?_⟩
  · have hW := hC.fullY t k hk
    have u := unrPl_step' (hμ (k + 1) (by omega) hk.le) hη
    have hp := parity_step (j := k) hr ht
    refine vacFix_of_inert _ _ P hW.inert ?_ ?_ hP u.1 u.2
    · rw [rank_Yc' (by omega), rank_Yc' (by omega)]; exact hp.1
    · rw [rank_Yc' (by omega), rank_Yc' (by omega)]; exact hp.2
  · have hW := hC.fullX t
    have u := unrPl_step' (hμ D.R.m (by omega) le_rfl) hη
    have hp := parity_step (j := D.R.m - 1) hr ht
    have hm : D.R.m - 1 + 1 = D.R.m := by omega
    rw [hm] at hp
    have hX : D.sp.X'.rank = D.R.r + D.R.m * D.R.t := D.sp.X'_rank
    refine vacFix_of_inert _ _ P hW.inert ?_ ?_ hP u.1 u.2
    · rw [rank_Yc' (by omega), hX]; exact hp.1
    · rw [rank_Yc' (by omega), hX]; exact hp.2
  · have hW := hC.fullP i t
    have u1 : UnrPl P (R.toLevCh.mu t ((i : ℕ) + 1)) := hμ ((i : ℕ) + 1) (by omega) i.2
    have hV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
    have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
    refine vacFix_of_inert _ _ P hW.inert ?_ ?_ hP u1 (unrPl_mul_inv' u1 hη)
    · rw [hV, hWr]; have := ht.pos; omega
    · left; rw [hV]; exact hr.add_odd ht
end GlobalTheory.VacFixInert
