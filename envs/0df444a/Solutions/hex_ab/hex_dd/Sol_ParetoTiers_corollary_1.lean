-- Prove2me | solution 1 for ParetoTiers.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:53:41.495773+00:00
-- url     : https://prove2.me/submissions/eb168a56-889d-466f-addf-c3a623864049

import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set
open ParetoTiers
private theorem primitive_const {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ioc a b, f x = c) : (∫ x in a..b, f x) = (b-a)*c := by
  calc
    _ = ∫ _ in a..b, c := intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x hx => hf x (by simpa [uIoc_of_le hab] using hx)))
    _ = _ := by simp

private theorem threshold_value (T : TypeDist) (F : Measure ℝ) (t L H : ℝ) (ht : t ∈ Icc T.lo T.hi)
    (hL : ∀ x ∈ Ioc T.lo t, alloc T F x = L)
    (hH : ∀ x ∈ Ioc t T.hi, alloc T F x = H) :
    utility T F t = t * (T.G t * L + (1 - T.G t) * H) := by
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlow (x : ℝ) (hx : x ∈ Icc T.lo t) :
      (∫ s in T.lo..x, alloc T F s) = (x-T.lo)*L :=
    primitive_const hx.1 fun y hy => hL y ⟨hy.1, hy.2.trans hx.2⟩
  have htop (x : ℝ) (hx : x ∈ Icc t T.hi) :
      (∫ s in T.lo..x, alloc T F s) = (t-T.lo)*L + (x-t)*H := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((alloc_mono T F).intervalIntegrable (a := T.lo) (b := t)) ((alloc_mono T F).intervalIntegrable (a := t) (b := x)),
      hlow t ⟨ht.1, le_rfl⟩, primitive_const hx.1 (fun y hy => hH y ⟨hy.1, hy.2.trans hx.2⟩)]
  let f := fun r => (r * alloc T F r - ∫ s in T.lo..r, alloc T F s) * T.g r
  have he₁ : ∀ x ∈ Ioc T.lo t, f x = (T.lo * L) * T.g x := by
    intro x hx
    dsimp [f]
    rw [hL x hx, hlow x ⟨hx.1.le,hx.2⟩]; ring
  have he₂ : ∀ x ∈ Ioc t T.hi, f x = (t * (H-L) + T.lo * L) * T.g x := by
    intro x hx
    dsimp [f]
    rw [hH x hx, htop x ⟨hx.1.le,hx.2⟩]; ring
  have onPiece (a b c : ℝ) (hab : a ≤ b) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi)
      (he : ∀ x ∈ Ioc a b, f x = c * T.g x) :
      IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = c * ∫ x in a..b, T.g x := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc a b → f x = c * T.g x :=
      Filter.Eventually.of_forall (fun x hx => he x (by simpa [uIoc_of_le hab] using hx))
    exact ⟨((hg a b ha hb).const_mul c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun x hx h => (hx h).symm)),
      (intervalIntegral.integral_congr_ae hae).trans (intervalIntegral.integral_const_mul ..)⟩
  have h₁ := onPiece _ _ _ ht.1 ⟨le_rfl,T.lo_lt_hi.le⟩ ht he₁
  have h₂ := onPiece _ _ _ ht.2 ht ⟨T.lo_lt_hi.le,le_rfl⟩ he₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ht) (hg _ _ ht ⟨T.lo_lt_hi.le,le_rfl⟩)
  rw [T.g_integral] at hadd
  change (∫ x in T.lo..T.hi, f x) + _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2,h₂.2, hlow t ⟨ht.1,le_rfl⟩]
  simp only [TypeDist.G, min_eq_left ht.2,max_eq_right ht.1]
  rw [show (∫ x in t..T.hi, T.g x) = 1 - ∫ x in T.lo..t,T.g x by linarith]
  ring

open intervalIntegral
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

private theorem threshold_exists (T : TypeDist) (F : Measure ℝ) (hd : IsDist01 F) (h2 : numTiers F = 2) :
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
  apply threshold_value _ _ _ _ _ (Ioo_subset_Icc_self ht)
  · intro x hx
    apply hL
    rw [← h₀,← he]
    exact ⟨strictG T ⟨le_rfl,T.lo_lt_hi.le⟩ ⟨hx.1.le,hx.2.trans ht.2.le⟩ hx.1,T.G_mono hx.2⟩
  · intro x hx
    apply hH
    rw [← he,← h₁]
    exact ⟨strictG T (Ioo_subset_Icc_self ht) ⟨ht.1.le.trans hx.1.le,hx.2⟩ hx.1,T.G_mono hx.2⟩

private theorem mean_le (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕) (F : Measure ℝ) (hF : F ∈ 𝓕) :
    mean F ≤ equityQ 𝓕 := by
  unfold equityQ
  apply le_csSup (s := mean '' 𝓕) _ (Set.mem_image_of_mem mean hF)
  refine ⟨1,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hd := h𝓕.1 μ hμ
  letI := hd.1
  have ha : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := hd.2
  have hi : Integrable (fun x : ℝ => x) μ := Integrable.of_bound measurable_id.aestronglyMeasurable 1 (ha.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  simpa [mean] using integral_mono_ae hi (integrable_const (1:ℝ)) (ha.mono fun x hx => hx.2)

theorem solution (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (h2 : numTiers F = 2) : ¬ IsStrictParetoImprovement T 𝓕 F := by
  rintro ⟨hf,hpi⟩
  obtain ⟨t,ht,he⟩ := threshold_exists T F (h𝓕.1 F hf) h2
  have h := hpi t (Ioo_subset_Icc_self ht)
  rw [he] at h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (mean_le _ h𝓕 _ hf) (T.lo_nonneg.trans ht.1.le))) h
