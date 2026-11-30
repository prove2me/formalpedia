-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.StepsC_of_refined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:37:04.225975+00:00
-- url     : https://prove2.me/submissions/669eed95-aa12-4c0e-a35a-5f9f02866d61

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_2b.hex_84.Thm_Formalism_MainNotions_BridgeLemma_gap_thresholds_of_height_bound
import Theorems.hex_10.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_CData_moderate_of_near_far
import Theorems.hex_83.hex_92.Thm_Formalism_MainNotions_BridgeLemma_CData_farPoint_of_count
import Theorems.hex_ea.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_epsilon_small_bounds
import Theorems.hex_bc.hex_99.Thm_Formalism_MainNotions_BridgeLemma_far_region_numerics
import Theorems.hex_73.hex_af.Thm_Formalism_MainNotions_BridgeLemma_cartan_distance_eq_zero_of_definite
import Theorems.hex_85.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_card_infinite_places_le_degree
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_6e.hex_58.Thm_Formalism_HermitianLatticeCounting_Final_S7_threshHead
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Classical
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (cε C₁ c₁ A A₂ : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hA₂ : 0 ≤ A₂) :
    ∃ C₀ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C cb : ℝ), 1 ≤ n₀ → C₀ ≤ C → DiscreteSeriesDecayBound D →
      StepsC' n₀ A C cb c₁ A₂ cε C₁ → StepsC n₀ A C cb c₁ (A₂ + 1) := by
  obtain ⟨Cf, -, hnum⟩ := far_region_numerics cε C₁ c₁ A hcε hcε2 hC₁ hc₁ hA
  obtain ⟨Ch, -, hH⟩ := Formalism.HermitianLatticeCounting.Final.S7.threshHead 0
  refine ⟨max Cf Ch, fun D n₀ C cb hn₀ hC hdec hS X hX => ?_⟩
  obtain ⟨s1, s2, s3, s4, Mod, hM, hpr, hnear, hcnt, hdeep⟩ := hS X hX
  refine ⟨s1, s2, s3, Mod, hM, hpr, ?_, hdeep⟩
  have hthr := (gap_thresholds_of_height_bound hH X hn₀ (le_trans (le_max_right _ _) hC) hX).1
  have hp : X.I.IsPosType X.e := hX.1.1.2.2.2.2.2.2.1.2.2.2.1
  obtain ⟨hq, hq2⟩ := X.qq_spec hX.1
  have hn1 : 1 ≤ X.I.n := le_trans hn₀ hX.1.1.1
  by_cases hq0 : X.qq = 0
  ·
    refine X.moderate_of_near_far hM s3 hp hA₂ le_rfl (Real.exp_pos _).le hnear fun x _ => ?_
    have hε := (epsilon_small_bounds hcε hcε2 hn1 (one_le_autInst_f X.I)).1
    have : X.farS (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) x = 0 := by
      unfold CData.farS
      refine ENNReal.tsum_eq_zero.2 fun γ => if_neg fun hh => hh.2 fun v => ?_
      unfold CData.dist
      rw [cartan_distance_eq_zero_of_definite (by have := hq v; unfold q0At AutInst.pAt AutInst.qAt at this; rw [hq0] at this; exact this)]
      exact hε.le
    rw [this]
    exact zero_le
  · have hq1 : 1 ≤ X.qq := Nat.one_le_iff_ne_zero.2 hq0
    have hrd := one_le_discriminant_root X.I
    have hb : 2 ≤ X.b := hX.1.1.2.2.1
    have hlog : 0 ≤ Real.log (X.b * X.I.rd) := Real.log_nonneg (by nlinarith)
    have hle : Cf * (X.I.n : ℝ) ^ 19 * (X.I.f : ℝ) ^ 5 * Real.log (X.b * X.I.rd) ≤ X.h := by
      refine le_trans ?_ hX.2.1
      gcongr
      exact le_trans (le_max_left _ _) hC
    have hg1 : (1 : ℝ) ≤ (X.g : ℝ) := by exact_mod_cast hX.1.1.2.2.2.2.2.2.2.1
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnum X.I.n X.qq X.I.f (Fintype.card (InfinitePlace X.I.F)) X.I.rd X.g X.b X.h hn1
      hq1 hq2 (one_le_autInst_f X.I) (card_infinite_places_le_degree X.I) hX.2.2.1 hb hrd hg1 hX.1.1.2.2.2.2.2.2.2.2.1 hle
    have hAc : 0 ≤ X.Acnt C₁ := by unfold CData.Acnt; positivity
    have hfar := X.farPoint_of_count D hdec hX.1 hthr s4 hq hq1 hAc (by positivity) n1 n2 n3 n4 n5 hcnt
    exact X.moderate_of_near_far hM s3 hp hA₂ (by positivity) n6 hnear hfar
end Formalism.MainNotions.BridgeLemma
