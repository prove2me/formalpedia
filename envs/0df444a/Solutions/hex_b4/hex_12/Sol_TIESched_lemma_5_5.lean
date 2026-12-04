-- Prove2me | solution 1 for TIESched.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:07:40.944487+00:00
-- url     : https://prove2.me/submissions/6ce268cb-e98c-452e-bf5c-cab6cf2b19be

import Mathlib

/-- Cesàro averages of the orbit of `x0`, as a recursive convex combination. -/
noncomputable def mkAvg {ι : Type*} (f : (ι → ℝ) → ι → ℝ) (x0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x0
  | n + 1 => ((n + 1 : ℝ) / (n + 2)) • mkAvg f x0 n + (1 - (n + 1 : ℝ) / (n + 2)) • f^[n + 1] x0

theorem mk_fix_one {ι : Type*} (C : Set (ι → ℝ)) (x0 : ι → ℝ) (hx0 : x0 ∈ C) (hC : IsCompact C)
    (hconv : Convex ℝ C) (f : (ι → ℝ) → ι → ℝ) (hmaps : Set.MapsTo f C C)
    (hcont : ContinuousOn f C)
    (haff : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t • x + (1 - t) • y) = t • f x + (1 - t) • f y) :
    ∃ z ∈ C, f z = z := by
  have hiter : ∀ n, f^[n] x0 ∈ C := fun n => hmaps.iterate n hx0
  have ht0 : ∀ n : ℕ, (0 : ℝ) ≤ (n + 1 : ℝ) / (n + 2) := fun n => by positivity
  have ht1 : ∀ n : ℕ, (n + 1 : ℝ) / (n + 2) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith
  have hy : ∀ n, mkAvg f x0 n ∈ C := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      exact hconv ih (hiter _) (ht0 n) (by linarith [ht1 n]) (by ring)
  have key : ∀ (n : ℕ) (i : ι), ((n : ℝ) + 1) * (f (mkAvg f x0 n) i - mkAvg f x0 n i) =
      f^[n + 1] x0 i - x0 i := by
    intro n
    induction n with
    | zero => intro i; simp [mkAvg]
    | succ n ih =>
      intro i
      have h2 : f^[n + 1 + 1] x0 = f (f^[n + 1] x0) := Function.iterate_succ_apply' f _ x0
      simp only [mkAvg]
      rw [haff _ (hy n) _ (hiter _) _ (ht0 n) (ht1 n), h2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      have := ih i
      push_cast
      field_simp
      linear_combination (n + 2 : ℝ) * this
  -- coordinate bounds
  have hbd : ∀ i : ι, ∃ B : ℝ, ∀ x ∈ C, |x i| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := ((hC.image (continuous_apply i)).isBounded).exists_norm_le
    exact ⟨B, fun x hx => by simpa [Real.norm_eq_abs] using hB _ ⟨x, hx, rfl⟩⟩
  obtain ⟨z, hzC, hz⟩ := hC.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hy))
  refine ⟨z, hzC, ?_⟩
  funext i
  obtain ⟨B, hB⟩ := hbd i
  have habs : |f z i - z i| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set S := C ∩ (fun x => f x i - x i) ⁻¹' Set.Icc (-ε) ε with hS
    have hSc : IsClosed S :=
      (((continuous_apply i).comp_continuousOn hcont).sub
        (continuous_apply i).continuousOn).preimage_isClosed_of_isClosed hC.isClosed isClosed_Icc
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ε)
    have hev : ∀ᶠ n in Filter.atTop, mkAvg f x0 n ∈ S := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      refine ⟨hy n, ?_⟩
      have hk := key n i
      have h1 := hB _ (hiter (n + 1))
      have h2 := hB _ hx0
      have hnpos : (0 : ℝ) < n + 1 := by positivity
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h2
      have hle : |f^[n + 1] x0 i - x0 i| ≤ 2 * B := by
        calc _ ≤ |f^[n + 1] x0 i| + |x0 i| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have h2B : 2 * B < ε * (n + 1) := by
        rw [div_lt_iff₀ hε] at hN; nlinarith
      have hd : |f (mkAvg f x0 n) i - mkAvg f x0 n i| * ((n : ℝ) + 1) ≤ ε * (n + 1) := by
        rw [← abs_of_pos hnpos, ← abs_mul, mul_comm, hk, abs_of_pos hnpos]; linarith
      have := le_of_mul_le_mul_right hd hnpos
      exact abs_le.1 this
    have hzS : z ∈ S := hSc.closure_subset (ClusterPt.mem_closure_of_mem hz S (show S ∈ Filter.map (mkAvg f x0) Filter.atTop from hev))
    exact abs_le.2 hzS.2
  exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)

theorem solution {ι : Type*} (K : Set (ι → ℝ)) (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) (Φ : Set ((ι → ℝ) → ι → ℝ))
    (hmaps : ∀ f ∈ Φ, Set.MapsTo f K K) (hcont : ∀ f ∈ Φ, ContinuousOn f K)
    (haff : ∀ f ∈ Φ, ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t • x + (1 - t) • y) = t • f x + (1 - t) • f y)
    (hcomm : ∀ f ∈ Φ, ∀ g ∈ Φ, ∀ x ∈ K, f (g x) = g (f x)) :
    ∃ x ∈ K, ∀ f ∈ Φ, f x = x := by
  classical
  let t : Φ → Set (ι → ℝ) := fun f => {x | x ∈ K ∧ f.1 x = x}
  have htc : ∀ f, IsClosed (t f) := by
    intro f
    have h := ((hcont f.1 f.2).prodMk continuousOn_id).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_diagonal (X := ι → ℝ))
    convert h using 1
    ext x; simp [t, Set.mem_diagonal_iff]
  have hsub : ∀ f, t f ⊆ K := fun f x hx => hx.1
  let C : Finset Φ → Set (ι → ℝ) := fun u => K ∩ ⋂ f ∈ u, t f
  have hCc : ∀ u, IsCompact (C u) := fun u =>
    hK.inter_right (isClosed_biInter fun f _ => htc f)
  have hCv : ∀ u, Convex ℝ (C u) := by
    intro u
    refine hconv.inter (convex_iInter₂ fun f _ => ?_)
    intro x hx y hy a b ha hb hab
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    rw [haff f.1 f.2 x hx.1 y hy.1 a ha (by linarith), hx.2, hy.2]
  have hCsub : ∀ u, C u ⊆ K := fun u x hx => hx.1
  have hCm : ∀ u, ∀ g ∈ Φ, Set.MapsTo g (C u) (C u) := by
    intro u g hg x hx
    refine ⟨hmaps g hg hx.1, ?_⟩
    simp only [Set.mem_iInter]
    intro f hf
    have hxf : x ∈ t f := Set.mem_iInter₂.1 hx.2 f hf
    exact ⟨hmaps g hg hx.1, by rw [hcomm f.1 f.2 g hg x hx.1, hxf.2]⟩
  have hne' : ∀ u : Finset Φ, (C u).Nonempty := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa [C] using hne
    | insert g u _ ih =>
      obtain ⟨x0, hx0⟩ := ih
      obtain ⟨z, hz, hgz⟩ := mk_fix_one (C u) x0 hx0 (hCc u) (hCv u) g.1 (hCm u g.1 g.2)
        ((hcont g.1 g.2).mono (hCsub u))
        (fun x hx y hy s hs0 hs1 => haff g.1 g.2 x (hCsub u hx) y (hCsub u hy) s hs0 hs1)
      refine ⟨z, hz.1, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_insert]
      rintro f (rfl | hf)
      · exact ⟨hz.1, hgz⟩
      · exact Set.mem_iInter₂.1 hz.2 f hf
  obtain ⟨x, hxK, hx⟩ := hK.inter_iInter_nonempty t htc hne'
  refine ⟨x, hxK, fun f hf => (Set.mem_iInter.1 hx ⟨f, hf⟩).2⟩
