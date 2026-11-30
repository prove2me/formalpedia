-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.exists_pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:50:34.409163+00:00
-- url     : https://prove2.me/submissions/08e166bd-e604-4e64-951b-8bb6d31de23f

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_11.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_or_of_add
import Theorems.hex_d2.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_pow
import Theorems.hex_b4.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_of_mul
import Theorems.hex_5e.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_one
import Theorems.hex_0c.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_not_unitAt_zero
import Theorems.hex_fd.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_ideal_eq_top
import Theorems.hex_73.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_chart_le_regAt
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_pow_mul_mem
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_mem_of_smul_mem
import Theorems.hex_fa.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_smul_mem_reg
import Theorems.hex_ac.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_coords_mem
import Theorems.hex_e9.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_frame_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hT : CoordTie o ξ x) {L : Lat ξ E} {r : ℕ} (hVB : L.IsVB r ⊤) {c : κ}
    (hc : x c ≠ 0) {h : Ω} (hh : h ∈ chartRing o x c) {v : E}
    (hM : ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p h → v ∈ L p) :
    ∃ n : ℕ, ∀ p : Cpt ξ, InChart ξ x c p → h ^ n • v ∈ L p := by
  let N : Ideal (chartRing o x c) :=
    { carrier := {s | ∃ n : ℕ, ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p s → h ^ n • v ∈ L p}
      add_mem' := by
        rintro u w ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, fun p hp hu => ?_⟩
        have hu' : unitAt ξ p ((u : Ω) + w) := hu
        rcases unitAt_or_of_add hT.gen p (chart_le_regAt hT hp u.2)
          (chart_le_regAt hT hp w.2) hu' with h1 | h1
        · rw [add_comm, pow_add, mul_smul]
          exact smul_mem_reg (L p) (pow_mem (chart_le_regAt hT hp hh) _) (hn p hp h1)
        · rw [pow_add, mul_smul]
          exact smul_mem_reg (L p) (pow_mem (chart_le_regAt hT hp hh) _) (hm p hp h1)
      zero_mem' := ⟨0, fun p _ hu => absurd hu (not_unitAt_zero p)⟩
      smul_mem' := by
        rintro t u ⟨n, hn⟩
        refine ⟨n, fun p hp hu => hn p hp ?_⟩
        have hu' : unitAt ξ p ((t : Ω) * u) := hu
        exact unitAt_of_mul (chart_le_regAt hT hp t.2) (chart_le_regAt hT hp u.2) hu' }
  have hN : N = ⊤ := ideal_eq_top hT hc N fun p₀ hp₀ => by
    obtain ⟨g, hg, b, hu, hspan, hfr⟩ := exists_frame_basic hT hVB hp₀
    refine ⟨⟨g, hg⟩, ?_, hu⟩
    have hmem : v ∈ Submodule.span Ω (Set.range b) := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have hreg : ∀ i, ∃ n : ℕ, (h * g) ^ n * a i ∈ chartRing o x c := fun i =>
      exists_pow_mul_mem hT hc (mul_mem hh hg) fun p hp hup => by
        have uh : unitAt ξ p h := unitAt_of_mul (chart_le_regAt hT hp hg)
          (chart_le_regAt hT hp hh) (by rwa [mul_comm] at hup)
        have ug : unitAt ξ p g := unitAt_of_mul (chart_le_regAt hT hp hh)
          (chart_le_regAt hT hp hg) hup
        refine coords_mem (hfr p hp ug).1 ?_ i
        rw [ha, ← (hfr p hp ug).2]
        exact hM p hp uh
    choose n hn using hreg
    have hm : ∀ i, (h * g) ^ (∑ i, n i) * a i ∈ chartRing o x c := fun i => by
      have hle : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have : (h * g) ^ (∑ i, n i) * a i = (h * g) ^ (∑ i, n i - n i) * ((h * g) ^ n i * a i) := by
        rw [← _root_.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [this]
      exact mul_mem (pow_mem (mul_mem hh hg) _) (hn i)
    refine ⟨∑ i, n i, fun p hp hup => ?_⟩
    have hup' : unitAt ξ p g := hup
    refine mem_of_smul_mem (L p) (unitAt_pow hup' (∑ i, n i)) ?_
    have h1 : g ^ (∑ i, n i) • h ^ (∑ i, n i) • v = ∑ i, ((h * g) ^ (∑ i, n i) * a i) • b i := by
      rw [← ha, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, mul_pow, mul_comm (g ^ _)]
    rw [h1]
    refine sum_mem fun i _ => smul_mem_reg (L p) (chart_le_regAt hT hp (hm i)) ?_
    rw [(hfr p hp hup').2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : chartRing o x c) ∈ N := by rw [hN]; trivial
  obtain ⟨n, hn⟩ := h1
  exact ⟨n, fun p hp => hn p hp (unitAt_one p)⟩
end GlobalTheory.CompanionTheory.Ar.TieFrame
