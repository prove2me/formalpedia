-- Prove2me | solution 1 for MongeApprox.Sparsify.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:00:37.506328+00:00
-- url     : https://prove2.me/submissions/e92f112d-21b7-437b-a7a3-ff8e47283991

import Mathlib
import Definitions.hex_99.hex_39.Def_MongeApprox_Sparsify_Quadrant

open MongeApprox.Sparsify

lemma eq14_lin {ι : Type*} {k : ℕ} (h : ι → ℤ × ℤ) (hinj : Function.Injective h) (c : ι → ℝ)
    (f : ℤ × ℤ → ℝ) (g : Fin k → ℤ × ℤ → ℝ) (hf : (Function.support f).Finite)
    (hg : ∀ t, (Function.support (g t)).Finite) :
    ∑ᶠ i, c i * (f (h i) + ∑ t, g t (h i)) =
      ∑ᶠ i, c i * f (h i) + ∑ t, ∑ᶠ i, c i * g t (h i) := by
  have fs : ∀ F : ℤ × ℤ → ℝ, (Function.support F).Finite →
      (Function.support fun i => c i * F (h i)).Finite := by
    intro F hF
    refine (hF.preimage hinj.injOn).subset ?_
    intro i hi
    simp only [Function.mem_support, Set.mem_preimage] at hi ⊢
    intro h0; exact hi (by rw [h0, mul_zero])
  simp_rw [mul_add, Finset.mul_sum]
  rw [finsum_add_distrib (fs f hf), finsum_sum_comm]
  · intro t _; exact fs (g t) (hg t)
  · refine (Set.Finite.subset (Set.finite_iUnion fun t => fs (g t) (hg t)) ?_)
    intro i hi
    simp only [Function.mem_support, Set.mem_iUnion] at hi ⊢
    by_contra hcon
    push Not at hcon
    exact hi (Finset.sum_eq_zero fun t _ => hcon t)

lemma eq14_sub {ι : Type*} (h : ι → ℤ × ℤ) (hinj : Function.Injective h) (c : ι → ℝ)
    (p : Prop) [Decidable p] (f g : ℤ × ℤ → ℝ) (hf : p → (Function.support f).Finite)
    (hg : p → (Function.support g).Finite) :
    ∑ᶠ i, c i * (if p then f (h i) - g (h i) else 0) =
      if p then ∑ᶠ i, c i * f (h i) - ∑ᶠ i, c i * g (h i) else 0 := by
  have fs : ∀ F : ℤ × ℤ → ℝ, (Function.support F).Finite →
      (Function.support fun i => c i * F (h i)).Finite := by
    intro F hF
    refine (hF.preimage hinj.injOn).subset ?_
    intro i hi
    simp only [Function.mem_support, Set.mem_preimage] at hi ⊢
    intro h0; exact hi (by rw [h0, mul_zero])
  split_ifs with hp
  · simp_rw [mul_sub]
    exact finsum_sub_distrib (fs f (hf hp)) (fs g (hg hp))
  · simp

lemma eq14_rect_finite (R : Rect) : R.toSet.Finite := by
  refine (R.positions : Set (ℤ × ℤ)).toFinite.subset ?_
  intro z hz
  simp only [Rect.toSet, Set.mem_ofPred_eq] at hz
  simp only [Rect.positions, Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Set.mem_Ico]
  omega

lemma eq14_mass_nonneg (f : ℤ × ℤ → ℝ) (hf : ∀ z, 0 ≤ f z) (S : Set (ℤ × ℤ)) :
    0 ≤ mass f S := by
  unfold mass
  exact finsum_nonneg fun z => finsum_nonneg fun _ => hf z

lemma eq14_mass_restrict (f : ℤ × ℤ → ℝ) (R : Rect) :
    mass (R.restrict f) R.toSet = mass f R.toSet := by
  unfold mass
  refine finsum_mem_congr rfl fun z hz => ?_
  classical
  simp [Rect.restrict, hz]

open Classical in
theorem solution (μ : ℤ × ℤ → ℝ) (hμ : ∀ z, 0 ≤ μ z) (hfin : (Function.support μ).Finite)
    {k : ℕ} (R : Fin k → Rect)
    (hdisj : ∀ t t', t ≠ t' → Disjoint (R t).toSet (R t').toSet)
    (ν : Fin k → ℤ × ℤ → ℝ)
    (hν : ∀ t, 0 < mass μ (R t).toSet → IsRectReplacement ((R t).restrict μ) (R t) (ν t)) :
    let μhat : ℤ × ℤ → ℝ := fun z =>
      (if ∃ t, 0 < mass μ (R t).toSet ∧ z ∈ (R t).toSet then 0 else μ z) +
        ∑ t, (if 0 < mass μ (R t).toSet then ν t z else 0)
    (∀ a, rowSum μhat a = rowSum μ a) ∧ (∀ b, colSum μhat b = colSum μ b) ∧
    (∀ (i j : ℤ) (t t' : Fin k), MongeApprox.Sparsify.StrictlyInside i j (R t) →
      MongeApprox.Sparsify.StrictlyInside i j (R t') → t = t') ∧
    ∀ i j : ℤ,
      ((∀ t, ¬ MongeApprox.Sparsify.StrictlyInside i j (R t)) → mass μhat (Q i j) = mass μ (Q i j)) ∧
      (∀ t, MongeApprox.Sparsify.StrictlyInside i j (R t) →
        mass μ (Q i j) ≤ mass μhat (Q i j) ∧
          mass μhat (Q i j) ≤ mass μ (Q i j) + mass μ (R t).toSet) := by
  intro μhat
  set act : Fin k → Prop := fun t => 0 < mass μ (R t).toSet with hact
  let D : Fin k → ℤ × ℤ → ℝ := fun t z =>
    if act t then ν t z - (R t).restrict μ z else 0
  have hpt : ∀ z, μhat z = μ z + ∑ t, D t z := by
    intro z
    have hsplit : ∀ t, (if act t then ν t z else 0) =
        D t z + (if act t ∧ z ∈ (R t).toSet then μ z else 0) := by
      intro t
      simp only [D, Rect.restrict]
      by_cases ha : act t
      · by_cases hm : z ∈ (R t).toSet
        · simp [ha, hm]
        · have := (hν t ha).2.1 z hm
          simp [ha, hm, this]
      · simp [ha]
    have hind : ∑ t, (if act t ∧ z ∈ (R t).toSet then μ z else 0) =
        if ∃ t, act t ∧ z ∈ (R t).toSet then μ z else 0 := by
      by_cases hz : ∃ t, act t ∧ z ∈ (R t).toSet
      · obtain ⟨t0, ha, hm⟩ := hz
        rw [if_pos ⟨t0, ha, hm⟩, Finset.sum_eq_single t0 (fun t _ ht => by
          have : z ∉ (R t).toSet := fun hm' => Set.disjoint_left.mp (hdisj t t0 ht) hm' hm
          simp [this]) (by simp), if_pos ⟨ha, hm⟩]
      · rw [if_neg hz]
        exact Finset.sum_eq_zero fun t _ => if_neg fun h => hz ⟨t, h⟩
    show (if ∃ t, act t ∧ z ∈ (R t).toSet then 0 else μ z) +
        ∑ t, (if act t then ν t z else 0) = μ z + ∑ t, D t z
    rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, hind]
    split_ifs <;> ring
  have hνfin : ∀ t, act t → (Function.support (ν t)).Finite := fun t ha =>
    (eq14_rect_finite (R t)).subset fun z hz => by
      by_contra hn; exact hz ((hν t ha).2.1 z hn)
  have hrfin : ∀ t, (Function.support ((R t).restrict μ)).Finite := fun t =>
    hfin.subset fun z hz => by
      simp only [Function.mem_support, Rect.restrict] at hz ⊢
      intro h0; apply hz; split_ifs <;> simp [h0]
  have hDfin : ∀ t, (Function.support (D t)).Finite := by
    intro t
    by_cases ha : act t
    · refine ((hνfin t ha).union (hrfin t)).subset ?_
      intro z hz
      simp only [Function.mem_support, D, if_pos ha] at hz
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      exact hz (by rw [hn.1, hn.2, sub_zero])
    · simp [D, ha]
  -- generic functional identity
  have key : ∀ {ι : Type} (h : ι → ℤ × ℤ), Function.Injective h → ∀ c : ι → ℝ,
      ∑ᶠ i, c i * μhat (h i) = ∑ᶠ i, c i * μ (h i) +
        ∑ t, (if act t then ∑ᶠ i, c i * ν t (h i) - ∑ᶠ i, c i * (R t).restrict μ (h i)
          else 0) := by
    intro ι h hinj c
    simp_rw [hpt]
    rw [eq14_lin h hinj c μ D hfin hDfin]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    exact eq14_sub h hinj c (act t) (ν t) ((R t).restrict μ) (hνfin t) (fun _ => hrfin t)
  have hmass : ∀ (f : ℤ × ℤ → ℝ) (S : Set (ℤ × ℤ)),
      mass f S = ∑ᶠ z, (if z ∈ S then (1 : ℝ) else 0) * f (id z) := by
    intro f S
    unfold mass
    rw [finsum_mem_def]
    refine finsum_congr fun z => ?_
    simp [Set.indicator_apply]
  have hinside : ∀ (i j : ℤ) (t t' : Fin k), MongeApprox.Sparsify.StrictlyInside i j (R t) →
      MongeApprox.Sparsify.StrictlyInside i j (R t') → t = t' := by
    intro i j t t' h1 h2
    by_contra hne
    refine Set.disjoint_left.mp (hdisj t t' hne) (show (i, j) ∈ (R t).toSet from ?_) ?_
    · simp only [MongeApprox.Sparsify.StrictlyInside] at h1
      simp only [Rect.toSet, Set.mem_ofPred_eq]; omega
    · simp only [MongeApprox.Sparsify.StrictlyInside] at h2
      simp only [Rect.toSet, Set.mem_ofPred_eq]; omega
  -- the Q-mass term of rectangle t
  have hQ : ∀ i j, mass μhat (Q i j) = mass μ (Q i j) +
      ∑ t, (if act t then mass (ν t) (Q i j) - mass ((R t).restrict μ) (Q i j) else 0) := by
    intro i j
    simp only [hmass]
    exact key id Function.injective_id _
  refine ⟨?_, ?_, hinside, ?_⟩
  · intro a
    have := key (fun b : ℤ => (a, b)) (fun b b' h => by simpa using h) (fun _ => 1)
    simp only [one_mul] at this
    unfold rowSum
    rw [this, add_eq_left]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ha
    · have := (hν t ha).2.2.1 a
      unfold rowSum at this
      rw [this, sub_self]
    · rfl
  · intro b
    have := key (fun a : ℤ => (a, b)) (fun a a' h => by simpa using h) (fun _ => 1)
    simp only [one_mul] at this
    unfold colSum
    rw [this, add_eq_left]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ha
    · have := (hν t ha).2.2.2.1 b
      unfold colSum at this
      rw [this, sub_self]
    · rfl
  · intro i j
    have zero_of : ∀ t, ¬ MongeApprox.Sparsify.StrictlyInside i j (R t) →
        (if act t then mass (ν t) (Q i j) - mass ((R t).restrict μ) (Q i j) else 0) = 0 := by
      intro t hn
      split_ifs with ha
      · rw [← ((hν t ha).2.2.2.2.2 i j).2.2 hn, sub_self]
      · rfl
    refine ⟨fun hnone => ?_, fun t0 ht0 => ?_⟩
    · rw [hQ, Finset.sum_eq_zero fun t _ => zero_of t (hnone t), add_zero]
    · rw [hQ, Finset.sum_eq_single t0 (fun t _ ht => zero_of t fun hs =>
        ht (hinside i j t t0 hs ht0)) (by simp)]
      split_ifs with ha
      · obtain ⟨h1, h2, -⟩ := (hν t0 ha).2.2.2.2.2 i j
        rw [eq14_mass_restrict] at h2
        have h3 := eq14_mass_nonneg ((R t0).restrict μ) (fun z => by
          simp only [Rect.restrict]; split_ifs <;> simp [hμ]) (Q i j)
        constructor <;> linarith
      · have := eq14_mass_nonneg μ hμ (R t0).toSet
        constructor <;> linarith
