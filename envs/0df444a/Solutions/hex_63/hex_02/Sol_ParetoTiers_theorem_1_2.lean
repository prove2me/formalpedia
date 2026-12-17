-- Prove2me | solution 2 for ParetoTiers.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:06:41.648438+00:00
-- url     : https://prove2.me/submissions/28942ef9-e0f8-4df4-afde-e514d4b28180

import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms
import Theorems.hex_d7.hex_c2.Thm_ParetoTiers_utility_at_two_tier_threshold
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set ParetoTiers intervalIntegral

private lemma gcdf (T : TypeDist) {x : ℝ} (hx : x ∈ Icc T.lo T.hi) :
    T.G x = ∫ s in T.lo..x, T.g s := by simp [TypeDist.G,min_eq_left hx.2,max_eq_right hx.1]

private lemma strictG (T : TypeDist) : StrictMonoOn T.G (Icc T.lo T.hi) := by
  intro x hx y hy hxy
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [gcdf T hx,gcdf T hy, ← intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ hx) (hg _ _ hx hy)]
  exact lt_add_of_pos_right _ (intervalIntegral_pos_of_pos_on (hg _ _ hx hy)
    (fun z hz => T.g_pos z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩) hxy)

private lemma cutoff (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ t ∈ Ioo T.lo T.hi, T.G t = p := by
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  have hc : ContinuousOn T.G (Icc T.lo T.hi) := by
    apply ContinuousOn.congr _ (fun x hx => gcdf T hx)
    have hh := continuousOn_primitive_interval (μ := volume) (a := T.lo) (b := T.hi)
      (f := T.g) (by rw [uIcc_of_le T.lo_lt_hi.le]; exact T.g_cont.integrableOn_Icc)
    simpa [uIcc_of_le T.lo_lt_hi.le] using hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.lo_lt_hi.le hc (show p ∈ Icc (T.G T.lo) (T.G T.hi) by simpa [h₀,h₁] using Ioo_subset_Icc_self hp)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro e; rw [← e,h₀] at he; linarith [hp.1]),
    lt_of_le_of_ne ht.2 (by intro e; rw [e,h₁] at he; linarith [hp.2])⟩,he⟩

private lemma two_law {F : Measure ℝ} (hd : IsDist01 F) {L H : ℝ} (hlt : L < H)
    (hs : F.support = {L,H}) :
    ∃ p ∈ Ioo (0:ℝ) 1, mean F = p*L+(1-p)*H ∧
      (∀ u ∈ Ioc (0:ℝ) p, quantile F u = L) ∧ (∀ u ∈ Ioc p 1, quantile F u = H) := by
  classical
  letI := hd.1
  have mems : ∀ᵐ x ∂F, x = L ∨ x = H := by
    filter_upwards [Measure.support_mem_ae (μ := F)] with x hx
    simpa [hs] using hx
  have bounds := Measure.support_subset_of_isClosed (μ := F) isClosed_Icc (show Icc (0:ℝ) 1 ∈ ae F from hd.2)
  rw [hs] at bounds
  have hL := bounds (show L ∈ ({L,H} : Set ℝ) by simp)
  have hH := bounds (show H ∈ ({L,H} : Set ℝ) by simp)
  let p := F.real (Iic L)
  have low (x : ℝ) (hx : x < L) : cdf F x = 0 := by
    have he : Iic x =ᵐ[F] (∅ : Set ℝ) := by
      filter_upwards [mems] with z hz
      change (z ∈ Iic x) = (z ∈ (∅ : Set ℝ))
      rcases hz with rfl | rfl <;> simp [hx.not_ge, (hx.trans hlt).not_ge]
    simpa [cdf] using measureReal_congr he
  have mid (x : ℝ) (hx : L ≤ x) (hy : x < H) : cdf F x = p := by
    apply measureReal_congr
    filter_upwards [mems] with z hz
    change (z ∈ Iic x) = (z ∈ Iic L)
    rcases hz with rfl | rfl <;> simp [hx,hy.not_ge,hlt.not_ge]
  have top : cdf F H = 1 := by
    have he : Iic H =ᵐ[F] (univ : Set ℝ) := by
      filter_upwards [mems] with z hz
      change (z ∈ Iic H) = (z ∈ (univ : Set ℝ))
      rcases hz with rfl | rfl <;> simp [hlt.le]
    simpa [cdf] using measureReal_congr he
  have pos (x : ℝ) (hxs : x ∈ F.support) (s : Set ℝ) (h : s ∈ nhds x) : 0 < F.real s :=
    ENNReal.toReal_pos (Measure.mem_support_iff_forall x |>.mp hxs s h).ne' (measure_ne_top _ _)
  have hp : 0 < p := by
    rw [← mid ((L+H)/2) (by linarith) (by linarith)]
    exact pos L (by simp [hs]) _ (Iic_mem_nhds (by linarith))
  have hp' : p < 1 := by
    have hc := pos H (by simp [hs]) (Iic L)ᶜ (by simpa using Ioi_mem_nhds hlt)
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at hc
    dsimp [p]; linarith
  refine ⟨p,⟨hp,hp'⟩,?_,?_,?_⟩
  · unfold mean
    calc
      _ = ∫ x, (Iic L).piecewise (fun _ => L) (fun _ => H) x ∂F := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [mems] with z hz
        rcases hz with rfl | rfl <;> simp [Set.piecewise,hlt.not_ge]
      _ = _ := by rw [integral_piecewise measurableSet_Iic integrableOn_const integrableOn_const]; simp only [setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub measurableSet_Iic, p]
  · intro u hu
    apply IsLeast.csInf_eq
    refine ⟨Or.inr ⟨hL,hu.2⟩,?_⟩
    rintro x (rfl | ⟨_,h⟩)
    · exact hL.2
    · by_contra! hx
      rw [low x hx] at h; linarith [hu.1]
  · intro u hu
    apply IsLeast.csInf_eq
    refine ⟨Or.inr ⟨hH,top.symm ▸ hu.2⟩,?_⟩
    rintro x (rfl | ⟨_,h⟩)
    · exact hH.2
    · by_contra! hx
      by_cases hxl : x < L
      · rw [low x hxl] at h; linarith [hu.1]
      · rw [mid x (le_of_not_gt hxl) hx] at h; linarith [hu.1]

private lemma threshold_exists (T : TypeDist) (F : Measure ℝ) (hd : IsDist01 F) (h2 : numTiers F = 2) :
    ∃ t ∈ Ioo T.lo T.hi, utility T F t = t * mean F := by
  obtain ⟨a,b,hab,hs⟩ := Set.encard_eq_two.mp h2
  obtain ⟨L,H,hlt,hs⟩ : ∃ L H : ℝ, L < H ∧ F.support = {L,H} := by
    rcases hab.lt_or_gt with h|h
    · exact ⟨a,b,h,hs⟩
    · exact ⟨b,a,h,by rw [hs,Set.pair_comm]⟩
  obtain ⟨p,hp,hm,hL,hH⟩ := two_law hd hlt hs
  obtain ⟨t,ht,he⟩ := cutoff T hp
  refine ⟨t,ht,?_⟩
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  rw [hm,← he]
  apply ParetoTiers.utility_at_two_tier_threshold _ _ _ _ _ (Ioo_subset_Icc_self ht)
  · intro x hx
    apply hL
    rw [← h₀,← he]
    exact ⟨strictG T ⟨le_rfl,T.lo_lt_hi.le⟩ ⟨hx.1.le,hx.2.trans ht.2.le⟩ hx.1,T.G_mono hx.2⟩
  · intro x hx
    apply hH
    rw [← he,← h₁]
    exact ⟨strictG T (Ioo_subset_Icc_self ht) ⟨ht.1.le.trans hx.1.le,hx.2⟩ hx.1,T.G_mono hx.2⟩

theorem solution (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA2 : Axiom2 𝓕) (F : Measure ℝ) (h2 : numTiers F = 2) :
    ¬ IsParetoImprovement T 𝓕 F := by
  rintro ⟨hf,hpi⟩
  obtain ⟨t,ht,he⟩ := threshold_exists T F (h𝓕.1 F hf) h2
  have hne : F ≠ Measure.dirac (equityQ 𝓕) := by
    rintro rfl
    have hsub := Measure.support_subset_of_isClosed (μ := Measure.dirac (equityQ 𝓕))
      (isClosed_singleton (x := equityQ 𝓕)) (by simp)
    have hc := Set.encard_le_encard hsub
    rw [← numTiers, h2, Set.encard_singleton] at hc
    norm_num at hc
  have h := hpi.1 t (Ioo_subset_Icc_self ht)
  rw [he] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (hA2 F hf hne) (T.lo_nonneg.trans_lt ht.1))
