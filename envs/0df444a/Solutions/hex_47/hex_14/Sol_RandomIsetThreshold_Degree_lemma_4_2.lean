-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:35.230101+00:00
-- url     : https://prove2.me/submissions/d6c17940-0fea-47b7-9476-2fb1cbc9a11f

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath

open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_2

namespace RandomIsetThreshold.Degree
namespace L42aux

variable {n r : ℕ}

lemma lexFirst_spec {P : Finset (Fin n) → Prop} (h : ∃ I, P I) : P (lexFirst P) := by
  classical
  unfold lexFirst
  have hne : (Finset.univ.filter P).Nonempty := by
    obtain ⟨I, hI⟩ := h
    exact ⟨I, by simp [hI]⟩
  dsimp only
  rw [dif_pos hne]
  have := Classical.choose_spec (Finset.mem_image.mp
    (Finset.min'_mem ((Finset.univ.filter P).image lexCode) (hne.image lexCode)))
  exact (Finset.mem_filter.mp this.1).2

lemma sqrt_sqDist_eq (x y : Vector n) :
    Real.sqrt (sqDist x y) =
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq]
  unfold sqDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.dist_eq, sq_abs]

lemma sqrt_sqDist_triangle (x y z : Vector n) :
    Real.sqrt (sqDist x z) ≤ Real.sqrt (sqDist x y) + Real.sqrt (sqDist y z) := by
  simp only [sqrt_sqDist_eq]
  exact dist_triangle _ _ _

lemma sqDist_comm (x y : Vector n) : sqDist x y = sqDist y x := by
  unfold sqDist
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqDist_nonneg (x y : Vector n) : 0 ≤ sqDist x y := by
  unfold sqDist
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma card_sdiff_le_sqDist (A B : Finset (Fin n)) :
    ((B \ A).card : ℝ) ≤ sqDist (indicator A) (indicator B) := by
  classical
  have h1 : ((B \ A).card : ℝ) = ∑ v, if v ∈ B \ A then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext v
    simp
  rw [h1]
  unfold sqDist indicator
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]

lemma one_step (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (A B : Finset (Fin n)) (x y : Vector n)
    (hA : sqDist x (indicator A) ≤ ε / 49 * A.card)
    (hB : sqDist y (indicator B) ≤ ε / 49 * B.card)
    (hAc : (A.card : ℝ) < 3 * L) (hBc : (B.card : ℝ) < 3 * L)
    (hxy : Real.sqrt (sqDist x y) ≤
      (1 / 2 - Real.sqrt (12 * (ε / 49) / ε)) * Real.sqrt (ε * L)) :
    sqDist (indicator A) (indicator B) < ε * L / 4 := by
  set s := Real.sqrt (ε * L) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hq : Real.sqrt (3 * (ε / 49) * L) = Real.sqrt (3 / 49) * s := by
    rw [hs, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have h12 : Real.sqrt (12 * (ε / 49) / ε) = 2 * Real.sqrt (3 / 49) := by
    have : 12 * (ε / 49) / ε = 2 ^ 2 * (3 / 49) := by field_simp; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hA' : Real.sqrt (sqDist (indicator A) x) < Real.sqrt (3 / 49) * s := by
    rw [sqDist_comm, ← hq]
    refine Real.sqrt_lt_sqrt (sqDist_nonneg _ _) (lt_of_le_of_lt hA ?_)
    have : (0 : ℝ) < ε / 49 := by positivity
    nlinarith
  have hB' : Real.sqrt (sqDist y (indicator B)) < Real.sqrt (3 / 49) * s := by
    rw [← hq]
    refine Real.sqrt_lt_sqrt (sqDist_nonneg _ _) (lt_of_le_of_lt hB ?_)
    have : (0 : ℝ) < ε / 49 := by positivity
    nlinarith
  have htri := sqrt_sqDist_triangle (indicator A) x (indicator B)
  have htri2 := sqrt_sqDist_triangle x y (indicator B)
  rw [h12] at hxy
  have hlt : Real.sqrt (sqDist (indicator A) (indicator B)) < s / 2 := by linarith
  have hsq := Real.sq_sqrt (sqDist_nonneg (indicator A) (indicator B))
  have hss : s ^ 2 = ε * L := Real.sq_sqrt (by positivity)
  have h0 := Real.sqrt_nonneg (sqDist (indicator A) (indicator B))
  nlinarith

/-- Discrete intermediate-value construction of the times `t_i` (proof of Lemma 4.2). -/
lemma chain_exists (I : ℕ → Finset (Fin n)) (b : ℝ) (hb : 0 < b) (m K : ℕ)
    (hstep : ∀ j < m * K, ∀ U : Finset (Fin n),
      ((I (j + 1) \ U).card : ℝ) < (I j \ U).card + b)
    (hchaos : ∀ i < K, ∀ t : ℕ → ℕ, (∀ k < i, t k < t (k + 1)) →
      (∀ k ≤ i, t k ≤ m * K - m) →
      2 * b < ((I (t i + m) \ (Finset.range (i + 1)).biUnion (fun k => I (t k))).card : ℝ)) :
    ∀ i ≤ K, ∃ t : ℕ → ℕ, (∀ k < i, t k < t (k + 1)) ∧ (∀ k ≤ i, t k ≤ k * m) ∧
      ∀ k, 1 ≤ k → k ≤ i →
        b ≤ ((I (t k) \ (Finset.range k).biUnion (fun j => I (t j))).card : ℝ) ∧
        ((I (t k) \ (Finset.range k).biUnion (fun j => I (t j))).card : ℝ) ≤ 2 * b := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero _), fun k _ => by simp, ?_⟩
    intro k h1 h2; omega
  | succ i ih =>
    intro hiK
    obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega)
    set U := (Finset.range (i + 1)).biUnion (fun k => I (t k)) with hU
    let g : ℕ → ℝ := fun j => ((I j \ U).card : ℝ)
    have hg0 : g (t i) = 0 := by
      have : I (t i) \ U = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro x hx
        rw [hU, Finset.mem_biUnion]
        exact ⟨i, by simp, hx⟩
      simp [g, this]
    have hmK : i * m ≤ m * K - m := by
      have : (i + 1) * m ≤ K * m := Nat.mul_le_mul_right m hiK
      have h2 : (i + 1) * m = i * m + m := by ring
      have h3 : K * m = m * K := by ring
      omega
    have hch := hchaos i (by omega) t ht1 (fun k hk => by
      have := ht2 k hk
      have : k * m ≤ i * m := Nat.mul_le_mul_right m hk
      omega)
    have hex : ∃ j, t i ≤ j ∧ b ≤ g j := ⟨t i + m, by omega, by simp only [g]; linarith⟩
    let js := Nat.find hex
    have hjs : t i ≤ js ∧ b ≤ g js := Nat.find_spec hex
    have hjs_le : js ≤ t i + m := Nat.find_min' hex ⟨by omega, by simp only [g]; linarith⟩
    have hjs_ne : js ≠ t i := by
      intro h
      have := hjs.2
      rw [h, hg0] at this
      linarith
    have hprev : g (js - 1) < b := by
      have := Nat.find_min hex (show js - 1 < js by omega)
      simp only [not_and, not_le] at this
      exact this (by omega)
    have hti : t i ≤ i * m := ht2 i le_rfl
    have hstep' := hstep (js - 1) (by
      have : i * m + m ≤ m * K := by
        have : (i + 1) * m ≤ K * m := Nat.mul_le_mul_right m hiK
        nlinarith
      omega) U
    have hjs1 : js - 1 + 1 = js := by omega
    rw [hjs1] at hstep'
    have hup : g js < 2 * b := by simp only [g] at hprev ⊢; linarith
    refine ⟨fun k => if k = i + 1 then js else t k, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; simp; omega
      · have : k < i := by omega
        simp [show k ≠ i + 1 by omega, show k ≠ i by omega]
        exact ht1 k this
    · intro k hk
      by_cases hki : k = i + 1
      · subst hki; simp
        have : (i + 1) * m = i * m + m := by ring
        omega
      · simp [hki]; exact ht2 k (by omega)
    · intro k hk1 hk2
      have hunion : ∀ k ≤ i + 1, (Finset.range k).biUnion
          (fun j => I (if j = i + 1 then js else t j)) =
          (Finset.range k).biUnion (fun j => I (t j)) := by
        intro k hk
        refine Finset.biUnion_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [show j ≠ i + 1 by omega]
      rw [hunion k hk2]
      by_cases hki : k = i + 1
      · subst hki
        simp only [if_true]
        rw [← hU]
        exact ⟨hjs.2, le_of_lt hup⟩
      · simp only [hki, if_false]
        exact ht3 k hk1 (by omega)

lemma biUnion_fin_eq [DecidableEq (Fin n)] (g : ℕ → Finset (Fin n)) (k : ℕ) :
    (Finset.univ : Finset (Fin k)).biUnion (fun j => g j.val) = (Finset.range k).biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j.val, j.isLt, hj⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩

lemma biUnion_filter_lt [DecidableEq (Fin n)] (g : ℕ → Finset (Fin n)) (K : ℕ) (i : Fin (K + 1))
    [DecidablePred (fun j : Fin (K + 1) => j < i)] :
    ((Finset.univ.filter (fun j : Fin (K + 1) => j < i)).biUnion fun j => g j.val) =
      (Finset.range i.val).biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j.val, Fin.lt_def.mp hj, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, by omega⟩, Fin.lt_def.mpr ha, h⟩

lemma empty_independent (hr : 1 ≤ r) (G : Cube n r) : Independent G ∅ := by
  intro e _ he
  have h1 := Finset.subset_empty.mp he
  have h2 := e.2
  rw [h1] at h2
  simp at h2
  omega

lemma main_incl {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (ε κ : ℝ) (hε : 0 < ε)
    (hr : 1 ≤ r) (f : Cube n r → Ω → Vector n) (z : PathSample n r × Ω)
    (hE : z ∈ eventE p ε κ f) (hS : z ∈ eventS p ε κ f)
    (hM : z ∈ eventM (n := n) (r := r) (Ω := Ω) p ε κ)
    (hC : z ∈ eventC p ε κ f) : z ∉ eventO (n := n) (r := r) (Ω := Ω) p ε κ := by
  classical
  intro hO
  set L := scale n r p with hLdef
  set m := blockLength n r p κ with hm
  set K := blockCount ε with hK
  have hT : horizon n r p ε κ = m * K := rfl
  set I : ℕ → Finset (Fin n) := fun j => foundSet p ε f (pathGraph z.1 j) z.2 with hIdef
  have hI : ∀ j ≤ m * K, Independent (pathGraph z.1 j) (I j) ∧ (1 + ε) * L ≤ (I j).card ∧
      Close (tolerance ε) (f (pathGraph z.1 j) z.2) (I j) := by
    intro j hj
    exact lexFirst_spec (hE j (hT ▸ hj))
  have hcard : ∀ j ≤ m * K, ((I j).card : ℝ) < 3 * L := fun j hj =>
    hM j (hT ▸ hj) _ (hI j hj).1
  have hL : 0 < L := by
    have := hM 0 (Nat.zero_le _) ∅ (empty_independent hr _)
    simp at this
    linarith
  set b := ε * L / 4 with hb
  have hb0 : 0 < b := by positivity
  have hstep : ∀ j < m * K, ∀ U : Finset (Fin n),
      ((I (j + 1) \ U).card : ℝ) < (I j \ U).card + b := by
    intro j hj U
    have hA := hI j (by omega)
    have hB := hI (j + 1) (by omega)
    have hd : sqDist (indicator (I j)) (indicator (I (j + 1))) < ε * L / 4 := by
      refine one_step ε L hε hL (I j) (I (j + 1)) (f (pathGraph z.1 j) z.2)
        (f (pathGraph z.1 (j + 1)) z.2) hA.2.2 hB.2.2 (hcard j (by omega))
        (hcard (j + 1) (by omega)) ?_
      have := hS j (by rw [hT]; exact hj)
      simpa [stabilityCoefficient, tolerance] using this
    have hsub : I (j + 1) \ U ⊆ (I j \ U) ∪ (I (j + 1) \ I j) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases h : x ∈ I j
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨hx.1, h⟩
    have h1 : ((I (j + 1) \ U).card : ℝ) ≤ (I j \ U).card + (I (j + 1) \ I j).card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have h2 := card_sdiff_le_sqDist (I j) (I (j + 1))
    linarith
  have hchaos : ∀ i < K, ∀ t : ℕ → ℕ, (∀ k < i, t k < t (k + 1)) →
      (∀ k ≤ i, t k ≤ m * K - m) →
      2 * b < ((I (t i + m) \ (Finset.range (i + 1)).biUnion (fun k => I (t k))).card : ℝ) := by
    intro i hi t ht1 ht2
    have hmono : StrictMono (fun j : Fin (i + 1) => t j.val) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      exact ht1 j.val j.isLt
    have := hC i hi (fun j : Fin (i + 1) => t j.val) hmono (fun j => by
      have := ht2 j.val (by omega)
      rw [hT]; exact this)
    have heq := biUnion_fin_eq (fun k => I (t k)) (i + 1)
    have : ε * L / 2 < ((I (t i + m) \
        (Finset.univ : Finset (Fin (i + 1))).biUnion (fun j => I (t j.val))).card : ℝ) := by
      convert this using 4
      rfl
    rw [heq] at this
    linarith
  obtain ⟨t, ht1, ht2, ht3⟩ := chain_exists I b hb0 m K hstep hchaos K le_rfl
  apply hO
  refine ⟨fun k => I (t k.val), fun k => t k.val, ?_, ?_, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro j
    exact ht1 j.val j.isLt
  · intro i
    have := ht2 i.val (by omega)
    have : i.val * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    rw [hT]; nlinarith
  · intro i
    have hi : t i.val ≤ m * K := by
      have := ht2 i.val (by omega)
      have : i.val * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    exact ⟨(hI _ hi).1, (hI _ hi).2.1⟩
  · intro i hi
    have h := ht3 i.val hi (by omega)
    have heq := biUnion_filter_lt (fun k => I (t k)) K i
    simp only []
    rw [heq]
    constructor
    · linarith [h.1]
    · have : 2 * b = ε * L / 2 := by rw [hb]; ring
      linarith [h.2]

end L42aux
end RandomIsetThreshold.Degree

open RandomIsetThreshold.Degree in
theorem solution
(n r : ℕ) (hr : 2 ≤ r) (hn : 4 ≤ n) (p : unitInterval)
    (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hκ : 0 < κ ∧ κ < 1 / Real.exp 1)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ ≤ 1 / 2)
    (hreg : Regime n r p (Real.exp 1) ξ)
    (hτ : noiseRate n r p κ ≤ 1 / 2)
    {Ω : Type u_lemma_4_2} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f)
 :
    sectionProbability (n := n) (r := r) p κ μ (eventE p ε κ f ∩ eventS p ε κ f) ≤
      sectionProbability (n := n) (r := r) p κ μ (eventM p ε κ)ᶜ +
      sectionProbability (n := n) (r := r) p κ μ ((eventO p ε κ)ᶜ ∩ eventM p ε κ) +
      sectionProbability (n := n) (r := r) p κ μ ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) := by
  haveI : MeasureTheory.IsProbabilityMeasure (ensembleLaw n r p κ) := by
    unfold ensembleLaw; infer_instance
  unfold sectionProbability
  have hsub : eventE p ε κ f ∩ eventS p ε κ f ⊆
      (eventM (n := n) (r := r) (Ω := Ω) p ε κ)ᶜ ∪
        ((eventO (n := n) (r := r) (Ω := Ω) p ε κ)ᶜ ∩ eventM p ε κ) ∪
        ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) := by
    rintro z ⟨hE, hS⟩
    by_cases hM : z ∈ eventM (n := n) (r := r) (Ω := Ω) p ε κ
    · by_cases hO : z ∈ eventO (n := n) (r := r) (Ω := Ω) p ε κ
      · by_cases hC : z ∈ eventC p ε κ f
        · exact absurd hO (L42aux.main_incl p ε κ hε.1 (by omega) f z hE hS hM hC)
        · exact Or.inr ⟨⟨hC, hE⟩, hM⟩
      · exact Or.inl (Or.inr ⟨hO, hM⟩)
    · exact Or.inl (Or.inl hM)
  refine (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans ?_
  refine (MeasureTheory.measureReal_union_le _ _).trans ?_
  gcongr
  exact MeasureTheory.measureReal_union_le _ _
