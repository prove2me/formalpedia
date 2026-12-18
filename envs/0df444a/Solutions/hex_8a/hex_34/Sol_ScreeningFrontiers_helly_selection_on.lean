-- Prove2me | solution 1 for ScreeningFrontiers.helly_selection_on
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:57.930794+00:00
-- url     : https://prove2.me/submissions/7e4c9113-6d0c-4ed2-af7c-5b9b06d11312

import Mathlib

open MeasureTheory Set Filter Topology

namespace HellyAux

lemma diag (E : Set ℝ) (hE : E.Countable) (f : ℕ → ℝ → ℝ) (B : ℝ)
    (hB : ∀ n, ∀ e ∈ E, |f n e| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ e ∈ E, ∃ L : ℝ, Tendsto (fun k => f (φ k) e) atTop (𝓝 L) := by
  have : Countable E := hE.to_subtype
  let x : ℕ → (E → Icc (-|B|) |B|) := fun n e =>
    ⟨f n e, by
      have h := hB n e e.2
      have h2 : |f n e| ≤ |B| := h.trans (le_abs_self B)
      exact ⟨by linarith [neg_abs_le (f n e)], le_trans (le_abs_self _) h2⟩⟩
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq x
  refine ⟨φ, hφ, fun e he => ⟨(a ⟨e, he⟩ : ℝ), ?_⟩⟩
  have h1 := tendsto_pi_nhds.1 hlim ⟨e, he⟩
  have h2 := (continuous_subtype_val.tendsto _).comp h1
  exact h2

lemma helly_real (F : ℕ → ℝ → ℝ) (B : ℝ) (hmono : ∀ n, Monotone (F n))
    (hB : ∀ n x, |F n x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x, ∃ L : ℝ, Tendsto (fun k => F (φ k) x) atTop (𝓝 L) := by
  set Q : Set ℝ := Set.range ((↑) : ℚ → ℝ) with hQ
  have hQc : Q.Countable := Set.countable_range _
  obtain ⟨φ1, hφ1, hlim1⟩ := diag Q hQc F B (fun n e _ => hB n e)
  choose! G hG using hlim1
  have hGmono : ∀ q ∈ Q, ∀ q' ∈ Q, q ≤ q' → G q ≤ G q' := fun q hq q' hq' h =>
    le_of_tendsto_of_tendsto' (hG q hq) (hG q' hq') (fun k => hmono _ h)
  have hGB : ∀ q ∈ Q, |G q| ≤ B := fun q hq =>
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hG q hq)) (fun k => hB _ _)
  have hdenseQ : ∀ a b : ℝ, a < b → ∃ q ∈ Q, a < q ∧ q < b := by
    intro a b hab
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨q, rfl⟩, h1, h2⟩
  let good : ℝ → Prop := fun x => ∀ ε > 0, ∃ q ∈ Q, ∃ q' ∈ Q, q < x ∧ x < q' ∧ G q' - G q < ε
  have hgood : ∀ x, good x → ∃ L, Tendsto (fun k => F (φ1 k) x) atTop (𝓝 L) := by
    intro x hx
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨q, hq, q', hq', hqx, hxq', hlt⟩ := hx (ε / 3) (by linarith)
    have e1 := (Metric.tendsto_atTop.1 (hG q hq)) (ε / 3) (by linarith)
    have e2 := (Metric.tendsto_atTop.1 (hG q' hq')) (ε / 3) (by linarith)
    obtain ⟨N1, hN1⟩ := e1
    obtain ⟨N2, hN2⟩ := e2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a1 := hN1 n (le_of_max_le_left hn)
    have a2 := hN2 n (le_of_max_le_right hn)
    have b1 := hN1 (max N1 N2) (le_max_left _ _)
    have b2 := hN2 (max N1 N2) (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at a1 a2 b1 b2
    have m1 := hmono (φ1 n) hqx.le
    have m2 := hmono (φ1 n) hxq'.le
    have m3 := hmono (φ1 (max N1 N2)) hqx.le
    have m4 := hmono (φ1 (max N1 N2)) hxq'.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hQne : ∀ x : ℝ, (Q ∩ Iio x).Nonempty := fun x => by
    obtain ⟨q, hq, h1, h2⟩ := hdenseQ (x - 1) x (by linarith)
    exact ⟨q, hq, h2⟩
  have hbdd : ∀ x : ℝ, BddAbove (G '' (Q ∩ Iio x)) := fun x =>
    ⟨B, by rintro _ ⟨q, ⟨hq, -⟩, rfl⟩; exact (le_abs_self _).trans (hGB q hq)⟩
  let H : ℝ → ℝ := fun x => sSup (G '' (Q ∩ Iio x))
  have hHmono : Monotone H := fun x y hxy =>
    csSup_le_csSup (hbdd y) ((hQne x).image G)
      (image_mono (inter_subset_inter_right _ (Iio_subset_Iio hxy)))
  have hbad : {x | ¬ good x} ⊆ {x | ¬ ContinuousAt H x} := by
    intro x hx hc
    apply hx
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
    obtain ⟨q', hq', h1, h2⟩ := hdenseQ x (x + δ / 2) (by linarith)
    have hlt : H x - ε / 2 < H x := by linarith
    obtain ⟨_, ⟨q, ⟨hq, hqx⟩, rfl⟩, hqH⟩ := exists_lt_of_lt_csSup ((hQne x).image G) hlt
    refine ⟨q, hq, q', hq', hqx, h1, ?_⟩
    have hy : dist (x + δ / 2) x < δ := by
      rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith
    have hHy := hδc hy
    rw [Real.dist_eq, abs_lt] at hHy
    have : G q' ≤ H (x + δ / 2) := le_csSup (hbdd _) ⟨q', ⟨hq', by simpa using h2⟩, rfl⟩
    linarith
  have hSc : {x | ¬ good x}.Countable := (hHmono.countable_not_continuousAt).mono hbad
  obtain ⟨φ2, hφ2, hlim2⟩ := diag {x | ¬ good x} hSc (fun n => F (φ1 n)) B (fun n e _ => hB _ _)
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, fun x => ?_⟩
  by_cases hx : good x
  · obtain ⟨L, hL⟩ := hgood x hx
    exact ⟨L, hL.comp hφ2.tendsto_atTop⟩
  · exact hlim2 x hx

end HellyAux

open HellyAux in
theorem solution (T : Set ℝ) (f : ℕ → ℝ → ℝ) (B : ℝ)
    (hmono : ∀ n, MonotoneOn (f n) T) (hB : ∀ n, ∀ t ∈ T, |f n t| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ∈ T, ∃ L : ℝ,
      Filter.Tendsto (fun k => f (φ k) t) Filter.atTop (nhds L) := by
  let S : ℕ → ℝ → Set ℝ := fun n x => insert (-B) (f n '' (T ∩ Iic x))
  have hbdd : ∀ n x, BddAbove (S n x) := fun n x => ⟨|B|, by
    rintro _ (rfl | ⟨s, ⟨hs, -⟩, rfl⟩)
    · exact neg_le_abs B
    · exact (le_abs_self _).trans ((hB n s hs).trans (le_abs_self B))⟩
  let F : ℕ → ℝ → ℝ := fun n x => sSup (S n x)
  have hFmono : ∀ n, Monotone (F n) := fun n x y hxy =>
    csSup_le_csSup (hbdd n y) (insert_nonempty _ _)
      (insert_subset_insert (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy))))
  have hFB : ∀ n x, |F n x| ≤ |B| := by
    intro n x
    rw [abs_le]
    constructor
    · have : -B ≤ F n x := le_csSup (hbdd n x) (mem_insert _ _)
      linarith [le_abs_self B]
    · exact csSup_le (insert_nonempty _ _) (by
        rintro _ (rfl | ⟨s, ⟨hs, -⟩, rfl⟩)
        · exact neg_le_abs B
        · exact (le_abs_self _).trans ((hB n s hs).trans (le_abs_self B)))
  have hFeq : ∀ n, ∀ t ∈ T, F n t = f n t := by
    intro n t ht
    apply IsGreatest.csSup_eq
    refine ⟨mem_insert_of_mem _ ⟨t, ⟨ht, (le_refl t : t ≤ t)⟩, rfl⟩, ?_⟩
    rintro _ (rfl | ⟨s, ⟨hs, hst⟩, rfl⟩)
    · have := hB n t ht; rw [abs_le] at this; linarith
    · exact hmono n hs ht hst
  obtain ⟨φ, hφ, hlim⟩ := helly_real F |B| hFmono hFB
  refine ⟨φ, hφ, fun t ht => ?_⟩
  obtain ⟨L, hL⟩ := hlim t
  exact ⟨L, by simpa [hFeq _ t ht] using hL⟩
