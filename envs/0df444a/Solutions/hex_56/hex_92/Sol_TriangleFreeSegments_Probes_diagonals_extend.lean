-- Prove2me | solution 1 for TriangleFreeSegments.Probes.diagonals_extend
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:24:25.670416+00:00
-- url     : https://prove2.me/submissions/d6cf1ead-4272-4baf-97ca-f17e5ff89512

import Mathlib
import Definitions.hex_d8.hex_31.Def_TriangleFreeSegments_Probes_Setting

lemma tri_C (a' : ℝ) (u v z : ℝ × ℝ) (hz : z ∈ segment ℝ u v) (hu : u.1 < a') (hz1 : a' ≤ z.1) :
    ∃ p ∈ segment ℝ u v, p.1 = a' ∧ z ∈ segment ℝ p v := by
  obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hz
  have h1 : (α • u + β • v).1 = α * u.1 + β * v.1 := by simp
  rw [h1] at hz1
  have hα1 : α = 1 - β := by linarith
  subst hα1
  have hd : a' - u.1 ≤ β * (v.1 - u.1) := by nlinarith
  have hd0 : 0 < a' - u.1 := by linarith
  have hvu : 0 < v.1 - u.1 := by
    by_contra h
    push_neg at h
    nlinarith
  set s := (a' - u.1) / (v.1 - u.1) with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hvu.le
  have hsβ : s ≤ β := by
    rw [hsdef, div_le_iff₀ hvu]; nlinarith
  have hβ1 : β ≤ 1 := by linarith
  have hsv : s * (v.1 - u.1) = a' - u.1 := by rw [hsdef]; field_simp
  refine ⟨(1 - s) • u + s • v, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩, ?_, ?_⟩
  · simp; nlinarith
  · rcases eq_or_lt_of_le (show s ≤ 1 by linarith) with h | h
    · have hb : β = 1 := by linarith
      subst hb
      simp
      exact right_mem_segment _ _ _
    · have h1s : (0:ℝ) < 1 - s := by linarith
      refine ⟨(1 - β) / (1 - s), (β - s) / (1 - s), div_nonneg hα h1s.le,
        div_nonneg (by linarith) h1s.le, by field_simp; ring, ?_⟩
      ext <;> simp <;> field_simp <;> ring

lemma tri_A1 (a' b' d' c : ℝ) (hba : b' < d') (hac : a' < c) (p q : ℝ × ℝ)
    (hp1 : a' ≤ p.1) (hp2 : p.1 < c) (hq1 : a' ≤ q.1) (hq2 : q.1 < c)
    (hp : p.2 < b') (hq : d' < q.2) :
    ∃ w ∈ segment ℝ p q, w ∈ segment ℝ (a', b') (c, d') := by
  set fp := (p.2 - b') * (c - a') - (d' - b') * (p.1 - a') with hfp
  set fq := (q.2 - b') * (c - a') - (d' - b') * (q.1 - a') with hfq
  have h1 : fp < 0 := by
    have : (p.2 - b') * (c - a') < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have : 0 ≤ (d' - b') * (p.1 - a') := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : 0 < fq := by
    have : (d' - b') * (c - a') < (q.2 - b') * (c - a') := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have : (d' - b') * (q.1 - a') < (d' - b') * (c - a') := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hden : 0 < fq - fp := by linarith
  set s := -fp / (fq - fp) with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hden]; linarith
  have hw : (1 - s) * fp + s * fq = 0 := by
    rw [hsdef]; field_simp; ring
  set w : ℝ × ℝ := (1 - s) • p + s • q with hwdef
  have hw1 : w.1 = (1 - s) * p.1 + s * q.1 := by simp [hwdef]
  have hw2 : w.2 = (1 - s) * p.2 + s * q.2 := by simp [hwdef]
  refine ⟨w, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩, ?_⟩
  have hx1 : a' ≤ w.1 := by rw [hw1]; nlinarith
  have hx2 : w.1 ≤ c := by rw [hw1]; nlinarith
  have hf : (w.2 - b') * (c - a') - (d' - b') * (w.1 - a') = 0 := by
    rw [hw1, hw2]
    have : (1 - s) * fp + s * fq = ((1 - s) * p.2 + s * q.2 - b') * (c - a') - (d' - b') * ((1 - s) * p.1 + s * q.1 - a') := by
      rw [hfp, hfq]; ring
    linarith
  have hca : 0 < c - a' := by linarith
  refine ⟨1 - (w.1 - a') / (c - a'), (w.1 - a') / (c - a'), ?_, div_nonneg (by linarith) hca.le, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one hca]; linarith
  · ext
    · simp; field_simp; ring
    · simp
      have : w.2 - b' = (d' - b') * (w.1 - a') / (c - a') := by
        field_simp; linarith
      field_simp
      field_simp at this
      linarith

lemma tri_lt (α β x y m : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1) (hx : x < m) (hy : y < m) :
    α * x + β * y < m := by
  have ex : x = (α + β) * x := by rw [hs]; ring
  have ey : y = (α + β) * y := by rw [hs]; ring
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg hα (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.2 h)]

lemma tri_gt (α β x y m : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1) (hx : m < x) (hy : m < y) :
    m < α * x + β * y := by
  have ex : x = (α + β) * x := by rw [hs]; ring
  have ey : y = (α + β) * y := by rw [hs]; ring
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg hα (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.2 h)]

lemma tri_A (a' b' d' c : ℝ) (hba : b' < d') (hac : a' < c) (p q z : ℝ × ℝ)
    (hp1 : a' ≤ p.1) (hp2 : p.1 < c) (hq1 : a' ≤ q.1) (hq2 : q.1 < c)
    (hp : p.2 < b' ∨ d' < p.2) (hq : q.2 < b' ∨ d' < q.2)
    (hz : z ∈ segment ℝ p q) (hz2 : b' ≤ z.2) (hz3 : z.2 ≤ d') :
    ∃ w ∈ segment ℝ p q, w ∈ segment ℝ (a', b') (c, d') := by
  have hzy : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → z = α • p + β • q → z.2 = α * p.2 + β * q.2 := by
    intro α β _ _ _ h; rw [h]; simp
  obtain ⟨α, β, hα, hβ, hs, hzz⟩ := hz
  have hy := hzy α β hα hβ hs hzz.symm
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exfalso
    first | linarith [tri_lt α β p.2 q.2 b' hα hβ hs hp hq] | linarith [tri_gt α β p.2 q.2 d' hα hβ hs hp hq]
  · exact tri_A1 a' b' d' c hba hac p q hp1 hp2 hq1 hq2 hp hq
  · rw [segment_symm]
    exact tri_A1 a' b' d' c hba hac q p hq1 hq2 hp1 hp2 hq hp
  · exfalso
    first | linarith [tri_lt α β p.2 q.2 b' hα hβ hs hp hq] | linarith [tri_gt α β p.2 q.2 d' hα hβ hs hp hq]

lemma tri_B (a' b' d' c : ℝ) (hba : b' < d') (hac : a' < c) (u v z : ℝ × ℝ)
    (hu1 : u.1 < c) (hv1 : v.1 < c)
    (hu : ¬ (a' ≤ u.1 ∧ b' ≤ u.2 ∧ u.2 ≤ d')) (hv : ¬ (a' ≤ v.1 ∧ b' ≤ v.2 ∧ v.2 ≤ d'))
    (hL : ∀ w ∈ segment ℝ u v, ¬ (w.1 = a' ∧ b' ≤ w.2 ∧ w.2 ≤ d'))
    (hz : z ∈ segment ℝ u v) (hz1 : a' ≤ z.1) (hz2 : b' ≤ z.2) (hz3 : z.2 ≤ d') :
    ∃ w ∈ segment ℝ u v, w ∈ segment ℝ (a', b') (c, d') := by
  have hy : ∀ w : ℝ × ℝ, a' ≤ w.1 → ¬ (a' ≤ w.1 ∧ b' ≤ w.2 ∧ w.2 ≤ d') → w.2 < b' ∨ d' < w.2 := by
    intro w h1 h2
    by_contra h
    push_neg at h
    exact h2 ⟨h1, h.1, h.2⟩
  have key : ∀ u v : ℝ × ℝ, u.1 < c → v.1 < c → a' ≤ v.1 → (v.2 < b' ∨ d' < v.2) → u.1 < a' →
      (∀ w ∈ segment ℝ u v, ¬ (w.1 = a' ∧ b' ≤ w.2 ∧ w.2 ≤ d')) →
      ∀ z ∈ segment ℝ u v, a' ≤ z.1 → b' ≤ z.2 → z.2 ≤ d' →
      ∃ w ∈ segment ℝ u v, w ∈ segment ℝ (a', b') (c, d') := by
    intro u v hu1 hv1 hv1' hvy hua hL z hz hz1 hz2 hz3
    obtain ⟨p, hp, hp1, hzp⟩ := tri_C a' u v z hz hua hz1
    have hpy : p.2 < b' ∨ d' < p.2 := by
      have := hL p hp
      rw [hp1] at this
      by_contra h
      push_neg at h
      exact this ⟨rfl, h.1, h.2⟩
    have hpc : p.1 < c := by rw [hp1]; exact hac
    obtain ⟨w, hw, hw'⟩ := tri_A a' b' d' c hba hac p v z (le_of_eq hp1.symm) hpc hv1' hv1 hpy hvy hzp hz2 hz3
    refine ⟨w, ?_, hw'⟩
    exact (convex_segment u v).segment_subset hp (right_mem_segment _ _ _) hw
  by_cases hau : a' ≤ u.1 <;> by_cases hav : a' ≤ v.1
  · exact tri_A a' b' d' c hba hac u v z hau hu1 hav hv1 (hy u hau hu) (hy v hav hv) hz hz2 hz3
  · push_neg at hav
    rw [segment_symm] at hz hL ⊢
    exact key v u hv1 hu1 hau (hy u hau hu) hav hL z hz hz1 hz2 hz3
  · push_neg at hau
    exact key u v hu1 hv1 hav (hy v hav hv) hau hL z hz hz1 hz2 hz3
  · exfalso
    push_neg at hau hav
    obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hz
    have : (α • u + β • v).1 = α * u.1 + β * v.1 := by simp
    rw [this] at hz1
    linarith [tri_lt α β u.1 v.1 a' hα hβ hs hau hav]

theorem tri_sol {ι : Type} (e : ι → (ℝ × ℝ) × (ℝ × ℝ)) (R : TriangleFreeSegments.Probes.Rect)
    (hin : ∀ i, TriangleFreeSegments.Probes.seg (e i) ⊆ R.inner)
    (P : TriangleFreeSegments.Probes.ProbeData) (hP : TriangleFreeSegments.Probes.IsProbe e R P) (i : ι) :
    (TriangleFreeSegments.Probes.seg (e i) ∩ TriangleFreeSegments.Probes.seg (TriangleFreeSegments.Probes.diag R P)).Nonempty ↔
      (TriangleFreeSegments.Probes.seg (e i) ∩ TriangleFreeSegments.Probes.probeRect R P).Nonempty := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hii, hiii, -⟩ := hP
  constructor
  · rintro ⟨w, hw, hw'⟩
    refine ⟨w, hw, ?_⟩
    have hdiag : segment ℝ (P.a', P.b') (R.c, P.d') ⊆ TriangleFreeSegments.Probes.probeRect R P := by
      apply Convex.segment_subset
      · exact (convex_Icc _ _).prod (convex_Icc _ _)
      · exact ⟨⟨le_refl _, h2.le⟩, ⟨le_refl _, h4.le⟩⟩
      · exact ⟨⟨h2.le, le_refl _⟩, ⟨h4.le, le_refl _⟩⟩
    exact hdiag hw'
  · rintro ⟨z, hz, hzP⟩
    have hzP' : P.a' ≤ z.1 ∧ z.1 ≤ R.c ∧ P.b' ≤ z.2 ∧ z.2 ≤ P.d' := by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := hzP
      exact ⟨a, b, c, d⟩
    have hmem := hin i
    have hu := hmem (left_mem_segment ℝ (e i).1 (e i).2)
    have hv := hmem (right_mem_segment ℝ (e i).1 (e i).2)
    have hu' := (hiii i).1
    have hv' := (hiii i).2
    have hnot : ∀ x : ℝ × ℝ, x ∈ R.inner → x ∉ TriangleFreeSegments.Probes.probeRect R P →
        ¬ (P.a' ≤ x.1 ∧ P.b' ≤ x.2 ∧ x.2 ≤ P.d') := by
      rintro x hx hxn ⟨c1, c2, c3⟩
      exact hxn ⟨⟨c1, hx.1.2.le⟩, ⟨c2, c3⟩⟩
    have hL : ∀ w ∈ segment ℝ (e i).1 (e i).2, ¬ (w.1 = P.a' ∧ P.b' ≤ w.2 ∧ w.2 ≤ P.d') := by
      rintro w hw ⟨c1, c2, c3⟩
      have := (hii i)
      exact Set.disjoint_left.mp this hw ⟨by simpa using c1, ⟨c2, c3⟩⟩
    obtain ⟨w, hw, hw'⟩ := tri_B P.a' P.b' P.d' R.c h4 h2 (e i).1 (e i).2 z hu.1.2 hv.1.2
      (hnot _ hu hu') (hnot _ hv hv') hL hz hzP'.1 hzP'.2.2.1 hzP'.2.2.2
    exact ⟨w, hw, hw'⟩

open TriangleFreeSegments.Probes in
theorem solution (k : ℕ) (hk : 1 ≤ k) (R : Rect) {N M : ℕ}
    (e : Fin N → (ℝ × ℝ) × (ℝ × ℝ)) (pr : Fin M → ProbeData) (h : ProbeSystem k R e pr) :
    let F : Fin N ⊕ Fin M → Set (ℝ × ℝ) :=
      Sum.elim (fun i => seg (e i)) (fun j => seg (diag R (pr j)))
    (interGraph F).CliqueFree 3 ∧ (k : ℕ∞) < (interGraph F).chromaticNumber := by
  intro F
  obtain ⟨hne, hinj, hin, hcf, hpr, hdisj, hcol⟩ := h
  have hLL : ∀ i i', (interGraph F).Adj (Sum.inl i) (Sum.inl i') ↔
      (interGraph (fun i => seg (e i))).Adj i i' := by
    intro i i'
    simp [interGraph, F]
  have hLR : ∀ i j, (interGraph F).Adj (Sum.inl i) (Sum.inr j) ↔
      (seg (e i) ∩ probeRect R (pr j)).Nonempty := by
    intro i j
    rw [← tri_sol e R hin (pr j) (hpr j) i]
    simp [interGraph, F]
  have hRR : ∀ j j', ¬ (interGraph F).Adj (Sum.inr j) (Sum.inr j') := by
    intro j j' hadj
    have hne : j ≠ j' := by
      intro h; subst h; exact hadj.ne rfl
    obtain ⟨_, x, hx, hx'⟩ := hadj
    have hsub : ∀ j, seg (diag R (pr j)) ⊆ probeRect R (pr j) := by
      intro j
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := hpr j
      apply Convex.segment_subset
      · exact (convex_Icc _ _).prod (convex_Icc _ _)
      · exact ⟨⟨le_refl _, h2.le⟩, ⟨le_refl _, h4.le⟩⟩
      · exact ⟨⟨h2.le, le_refl _⟩, ⟨h4.le, le_refl _⟩⟩
    exact Set.disjoint_left.mp (hdisj hne) (hsub j hx) (hsub j' hx')
  have hT : ∀ i i' j, (interGraph (fun i => seg (e i))).Adj i i' →
      (seg (e i) ∩ probeRect R (pr j)).Nonempty → (seg (e i') ∩ probeRect R (pr j)).Nonempty → False := by
    intro i i' j hadj h1 h2
    obtain ⟨hne, x, hx, hx'⟩ := hadj
    exact Set.disjoint_left.mp ((hpr j).2.2.2 i i' hne h1 h2) hx hx'
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
    rcases a with i | ja <;> rcases b with i' | jb <;> rcases c with i'' | jc
    · exact hcf _ ((SimpleGraph.is3Clique_triple_iff).2 ⟨(hLL _ _).1 hab, (hLL _ _).1 hac, (hLL _ _).1 hbc⟩)
    · exact hT i i' jc ((hLL _ _).1 hab) ((hLR _ _).1 hac) ((hLR _ _).1 hbc)
    · exact hT i i'' jb ((hLL _ _).1 hac) ((hLR _ _).1 hab) ((hLR _ _).1 (hbc.symm))
    · exact hRR _ _ hbc
    · exact hT i' i'' ja ((hLL _ _).1 hbc) ((hLR _ _).1 hab.symm) ((hLR _ _).1 hac.symm)
    · exact hRR _ _ hac
    · exact hRR _ _ hab
    · exact hRR _ _ hab
  · by_contra hlt
    push_neg at hlt
    obtain ⟨C⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable.1 hlt)
    obtain ⟨j, hj⟩ := hcol (Fin k) (fun i => C (Sum.inl i)) (by
      intro i i' hadj
      exact C.valid ((hLL _ _).2 hadj))
    have hfin : (Set.univ : Set (Fin k)).ncard = k := by simp
    have himg : ((fun i => C (Sum.inl i)) '' {i | (seg (e i) ∩ probeRect R (pr j)).Nonempty}) = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [hfin]; exact hj) (Set.toFinite _)
    have : C (Sum.inr j) ∈ ((fun i => C (Sum.inl i)) '' {i | (seg (e i) ∩ probeRect R (pr j)).Nonempty}) := by
      rw [himg]; trivial
    obtain ⟨i, hi, hieq⟩ := this
    exact C.valid ((hLR i j).2 hi) hieq
