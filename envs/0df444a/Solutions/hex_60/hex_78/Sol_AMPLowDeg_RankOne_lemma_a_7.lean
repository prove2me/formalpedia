-- Prove2me | solution 1 for AMPLowDeg.RankOne.lemma_a_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.301136+00:00
-- url     : https://prove2.me/submissions/230602bf-bd38-4616-9c69-8d5abcde36db

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_85.hex_20.Thm_AMPLowDeg_RankOne_eq_a_2c
import Theorems.hex_29.hex_b5.Thm_AMPLowDeg_RankOne_scalarF_bounds

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace AMPLD_FS2
open AMPLowDeg.RankOne

lemma poly_hasDerivAt (π : Measure ℝ) (q : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 / 4 - m2 π * x / 2) (q / 2 - m2 π / 2) q := by
  have := ((hasDerivAt_pow 2 q).div_const 4).sub (((hasDerivAt_id' q).const_mul (m2 π)).div_const 2)
  refine this.congr_deriv ?_
  norm_num; ring

lemma psi_hasDerivAt (π : Measure ℝ)
    (hI : ∀ s : ℝ, 0 < s → HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s)
    (q : ℝ) (hq : 0 < q) : HasDerivAt (Psi π) ((q - scalarF π q) / 2) q := by
  have h := (poly_hasDerivAt π q).add (hI q hq)
  have h2 : HasDerivAt (Psi π) (q / 2 - m2 π / 2 + (m2 π - scalarF π q) / 2) q := h
  exact h2.congr_deriv (by ring)

lemma psi_hasDerivWithinAt_zero (π : Measure ℝ)
    (hI0 : HasDerivWithinAt (MI π) ((m2 π - scalarF π 0) / 2) (Ici 0) 0) :
    HasDerivWithinAt (Psi π) (-(scalarF π 0) / 2) (Ici 0) 0 := by
  have h := ((poly_hasDerivAt π 0).hasDerivWithinAt (s := Ici 0)).add hI0
  have h2 : HasDerivWithinAt (Psi π) (0 / 2 - m2 π / 2 + (m2 π - scalarF π 0) / 2) (Ici 0) 0 := h
  exact h2.congr_deriv (by ring)

end AMPLD_FS2

open AMPLowDeg.RankOne AMPLD_FS2

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (hmom : AllMomentsFinite π) :
    qAMP π ∈ qAMPSet π ∧
    0 < mean π ^ 2 ∧ mean π ^ 2 ≤ qAMP π ∧ qAMP π ≤ m2 π ∧
    IsLeast {q : ℝ | 0 ≤ q ∧ scalarF π q = q} (qAMP π) ∧
    ∫ p, (eta π (qAMP π) (qAMP π * p.1 + Real.sqrt (qAMP π) * p.2)) ^ 2
        ∂(π.prod (gaussianReal 0 1)) = qAMP π ∧
    ∫ p, (deriv (eta π (qAMP π)) (qAMP π * p.1 + Real.sqrt (qAMP π) * p.2)) ^ 2
        ∂(π.prod (gaussianReal 0 1)) ≤ 1 := by
  obtain ⟨hI, hFd, hFc, hI0⟩ := eq_a_2c π hmean hmom
  have hb := scalarF_bounds π hmom
  set F := scalarF π with hFdef
  have hF0 : F 0 = mean π ^ 2 := by simp [F, scalarF]
  have hm2pos : 0 < mean π ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hmean))
  have hm2 : 0 ≤ m2 π := le_trans hm2pos.le ((hb 0 le_rfl).1.trans (hb 0 le_rfl).2)
  have hFcont : ContinuousOn F (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ x from hx) with h | h
    · subst h; exact hFc
    · exact (hFd x h).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun q => q - F q with hg
  have hgc : ContinuousOn g (Ici 0) := continuousOn_id.sub hFcont
  have hg0 : g 0 < 0 := by simp only [g, hF0]; linarith
  set Z : Set ℝ := Icc 0 (m2 π) ∩ g ⁻¹' {0} with hZ
  have hZne : Z.Nonempty := by
    have hsub := intermediate_value_Icc hm2 (hgc.mono Icc_subset_Ici_self)
    have h0 : (0:ℝ) ∈ Icc (g 0) (g (m2 π)) := ⟨hg0.le, by simp only [g]; linarith [(hb _ hm2).2]⟩
    obtain ⟨c, hc, hgc0⟩ := hsub h0
    exact ⟨c, hc, hgc0⟩
  have hZclosed : IsClosed Z :=
    (hgc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZbdd : BddBelow Z := ⟨0, fun q hq => hq.1.1⟩
  set qs := sInf Z with hqsdef
  have hqsZ : qs ∈ Z := hZclosed.csInf_mem hZne hZbdd
  have hgqs : F qs = qs := by
    have := hqsZ.2; simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at this; linarith
  have hqs_pos : 0 < qs := by
    rcases eq_or_lt_of_le hqsZ.1.1 with h | h
    · exfalso; have := hgqs; rw [← h] at this; rw [hF0] at this; linarith
    · exact h
  have hneg : ∀ q, 0 ≤ q → q < qs → g q < 0 := by
    intro q hq0 hq
    by_contra h; push Not at h
    have hsub := intermediate_value_Icc hq0 (hgc.mono Icc_subset_Ici_self)
    obtain ⟨c, hc, hgc0⟩ := hsub ⟨hg0.le, h⟩
    have hcZ : c ∈ Z := ⟨⟨hc.1, le_trans hc.2 (le_trans hq.le hqsZ.1.2)⟩, hgc0⟩
    have := csInf_le hZbdd hcZ
    linarith [hc.2]
  have hPsi : ∀ q, 0 < q → HasDerivAt (Psi π) ((q - F q) / 2) q := psi_hasDerivAt π hI
  have hPsi0 := psi_hasDerivWithinAt_zero π hI0
  have hset : ∀ q ∈ qAMPSet π, 0 < q ∧ F q = q := by
    rintro q ⟨hq0, hd, _⟩
    rcases eq_or_lt_of_le hq0 with h | h
    · exfalso; subst h
      have := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd hPsi0
      rw [show scalarF π 0 = F 0 from rfl, hF0] at this; linarith
    · refine ⟨h, ?_⟩
      have := (hPsi q h).unique (hd.hasDerivAt (Ici_mem_nhds h))
      linarith
  set G := ∫ p, (deriv (eta π qs) (qs * p.1 + Real.sqrt qs * p.2)) ^ 2
        ∂(π.prod (gaussianReal 0 1)) with hGdef
  have hgd : HasDerivAt g (1 - G) qs := (hasDerivAt_id qs).sub (hFd qs hqs_pos)
  have hGle : G ≤ 1 := by
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (hgd.hasDerivWithinAt (s := Iio qs))
    have hs : Iio qs \ {qs} = Iio qs := by simp
    rw [hs] at hlim
    have hev : ∀ᶠ t in 𝓝[<] qs, 0 ≤ slope g qs t := by
      filter_upwards [Ioo_mem_nhdsLT hqs_pos] with t ht
      rw [slope_def_field]
      have hgq : g qs = 0 := by simp only [g]; linarith
      rw [hgq, sub_zero]
      exact div_nonneg_of_nonpos (hneg t ht.1.le ht.2).le (by linarith [ht.2])
    have := ge_of_tendsto hlim hev
    linarith
  have hev2 : derivWithin (Psi π) (Ici 0) =ᶠ[𝓝 qs] fun t => (t - F t) / 2 := by
    filter_upwards [Ioi_mem_nhds hqs_pos] with t ht
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact (hPsi t ht).deriv
  have h2 : HasDerivAt (derivWithin (Psi π) (Ici 0)) ((1 - G) / 2) qs :=
    (hgd.div_const 2).congr_of_eventuallyEq hev2
  have hmem : qs ∈ qAMPSet π := by
    refine ⟨hqs_pos.le, ?_, (1 - G) / 2, by linarith, h2.hasDerivWithinAt⟩
    have := (hPsi qs hqs_pos).hasDerivWithinAt (s := Ici 0)
    rwa [hgqs, sub_self, zero_div] at this
  have hleast : IsLeast (qAMPSet π) qs := by
    refine ⟨hmem, fun q hq => ?_⟩
    obtain ⟨hq0, hfq⟩ := hset q hq
    apply csInf_le hZbdd
    refine ⟨⟨hq0.le, ?_⟩, ?_⟩
    · rw [← hfq]; exact (hb q hq0.le).2
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, g]; linarith
  have hqAMP : qAMP π = qs := hleast.csInf_eq
  rw [hqAMP]
  refine ⟨hmem, hm2pos, ?_, hqsZ.1.2, ?_, ?_, hGle⟩
  · rw [← hgqs]; exact (hb qs hqs_pos.le).1
  · refine ⟨⟨hqs_pos.le, hgqs⟩, fun q hq => ?_⟩
    obtain ⟨h0, hfq⟩ := hq
    apply csInf_le hZbdd
    refine ⟨⟨h0, ?_⟩, ?_⟩
    · rw [← hfq]; exact (hb q h0).2
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, g]; linarith
  · have : F qs = ∫ p, (eta π qs (qs * p.1 + Real.sqrt qs * p.2)) ^ 2
        ∂(π.prod (gaussianReal 0 1)) := by simp [F, scalarF, hqs_pos.ne']
    rw [← this, hgqs]
