-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_Shat_T
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:59.285191+00:00
-- url     : https://prove2.me/submissions/19075f47-8fc2-472f-9d5b-07b2d270f130

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_80.hex_bf.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii
import Theorems.hex_20.hex_7f.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_ctight
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_shatT
open RankBasedSDI.LoadBalancing

theorem busy_bounds {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ s : ℝ, 0 ≤ s → 0 ≤ S.T n i ω s ∧ S.T n i ω s ≤ s := by
  filter_upwards [S.busy n i] with ω hω s hs
  rw [hω s hs]
  constructor
  · exact intervalIntegral.integral_nonneg hs fun u _ => by split_ifs <;> norm_num
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
      (f := fun r => if 0 < S.X n i ω r then (1 : ℝ) else 0) (fun r _ => by
        split_ifs <;> norm_num)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs, one_mul] at this
    exact (le_abs_self _).trans this

theorem mu_sqrt_atTop {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (i : Fin N) :
    Tendsto (fun n : ℕ => S.mu n i / Real.sqrt n) atTop atTop := by
  have h1 := H.tendsto_muHat i
  have h2 : Tendsto (fun n : ℕ => H.mu i * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (H.mu_pos i)
  refine (h1.add_atTop h2).congr fun n => ?_
  have : (n : ℝ) / Real.sqrt n = Real.sqrt n := Real.div_sqrt
  show _ = S.mu n i / Real.sqrt n
  rw [sub_div, mul_comm (n : ℝ), mul_div_assoc, this]
  ring

end Aux_RankBasedSDI_shatT

open Aux_RankBasedSDI_shatT RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    UocInProb S.P (fun n ω t i => Shat S n ω (S.T n i ω t) i - Shat S n ω t i)
      (fun _ _ => 0) := by
  intro t ht ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | het
  · exact Eventually.of_forall fun _ => le_top
  set η : ℝ := e.toReal / 2 with hη
  have hηpos : 0 < η := by
    have := ENNReal.toReal_pos he.ne' het
    positivity
  have he2 : ENNReal.ofReal η + ENNReal.ofReal η = e := by
    rw [← ENNReal.ofReal_add hηpos.le hηpos.le, hη, add_halves, ENNReal.ofReal_toReal het]
  set ε' : ℝ := ε / ((N : ℝ) + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hmod⟩ := (lemma_4_4_ii_ctight S H).2.2 t ht ε' hε'pos η hηpos
  obtain ⟨K, hK⟩ := (lemma_4_4_iii S H μ₀ hIC).2.1.1 t ht η hηpos
  set K' : ℝ := max K 0 with hK'
  have hmu : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N, (K' + 1) / δ ≤ S.mu n i / Real.sqrt n :=
    eventually_all.2 fun i => (mu_sqrt_atTop H i).eventually_ge_atTop _
  filter_upwards [hmod, hK, hmu, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  refine le_trans ?_ (le_of_eq he2)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add hn1 hn2))
  filter_upwards [ae_all_iff.2 fun i => busy_bounds S n i] with ω hT hmem
  change ENNReal.ofReal ε ≤ _ at hmem
  show ω ∈ {ω | ENNReal.ofReal ε' < modulus (Shat S n ω) t δ} ∪
    {ω | ENNReal.ofReal K < supDist (Lhat S n ω) (fun _ _ => 0) t}
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn4)
  -- each coordinate is small
  have hcoord : ∀ s ∈ Set.Icc 0 t, ∀ i : Fin N,
      |Shat S n ω (S.T n i ω s) i - Shat S n ω s i| ≤ ε' := by
    intro s hs i
    obtain ⟨hT0, hTs⟩ := hT i s hs.1
    have hL : Lhat S n ω s i ≤ K' := by
      have h1 : ENNReal.ofReal (∑ j, |Lhat S n ω s j - 0|) ≤ ENNReal.ofReal K' := by
        refine le_trans ?_ (hc2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        unfold supDist
        exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ j, |Lhat S n ω r j - 0|)) s hs le_rfl
      have h2 := (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h1
      have h3 := Finset.single_le_sum (f := fun j => |Lhat S n ω s j - 0|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [sub_zero] at h2 h3
      exact (le_abs_self _).trans (h3.trans h2)
    have hgap : s - S.T n i ω s ≤ δ := by
      have hmu_pos := S.mu_pos n i
      have hLdef : Lhat S n ω s i = S.mu n i * (s - S.T n i ω s) / Real.sqrt n := rfl
      have h4 := hn3 i
      have h5 : S.mu n i * (s - S.T n i ω s) ≤ K' * Real.sqrt n := by
        rw [hLdef, div_le_iff₀ hsqrt] at hL; exact hL
      have h6 : (K' + 1) * Real.sqrt n ≤ δ * S.mu n i := by
        rw [div_le_div_iff₀ hδ hsqrt] at h4; linarith
      have hK'0 : 0 ≤ K' := le_max_right _ _
      by_contra hc
      push Not at hc
      have : δ * S.mu n i < (s - S.T n i ω s) * S.mu n i := mul_lt_mul_of_pos_right hc hmu_pos
      nlinarith
    have hm : ENNReal.ofReal (∑ j, |Shat S n ω (S.T n i ω s) j - Shat S n ω s j|) ≤
        ENNReal.ofReal ε' := by
      refine le_trans ?_ hc1
      unfold modulus
      refine le_iSup_of_le (S.T n i ω s) (le_iSup_of_le s (le_iSup_of_le ⟨⟨hT0, hTs.trans hs.2⟩,
        hs, ?_⟩ le_rfl))
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hgap
    have h7 := (ENNReal.ofReal_le_ofReal_iff hε'pos.le).1 hm
    exact (Finset.single_le_sum (f := fun j => |Shat S n ω (S.T n i ω s) j - Shat S n ω s j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h7
  have hsum : supDist (fun t i => Shat S n ω (S.T n i ω t) i - Shat S n ω t i) (fun _ _ => 0) t ≤
      ENNReal.ofReal (N * ε') := by
    unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    calc ∑ i, |Shat S n ω (S.T n i ω s) i - Shat S n ω s i - 0|
        ≤ ∑ _i : Fin N, ε' := Finset.sum_le_sum fun i _ => by simpa using hcoord s hs i
      _ = N * ε' := by simp
  have hlt : (N : ℝ) * ε' < ε := by
    rw [hε', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd (hmem.trans hsum) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hε).2 hlt))
