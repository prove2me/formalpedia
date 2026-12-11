-- Prove2me | solution 1 for DRSub4633.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:31:56.10609+00:00
-- url     : https://prove2.me/submissions/3e89bef0-789f-4c2a-99d7-100b7ead342b

import Definitions.hex_ef.hex_4f.Def_GeomDRSub_IsDRSubmodular

open Set
open scoped BigOperators

private def chain {m : ℕ} (p q : Fin m → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => if j.val < k then p j else q j)

private def slice {m : ℕ} (p q : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  chain p (Function.update q i t) i.val

private theorem slice_apply {m : ℕ} (p q : Fin m → ℝ) (i j : Fin m) (t : ℝ) :
    slice p q i t j = if j.val < i.val then p j else if j = i then t else q j := by
  simp [slice, chain, Function.update_apply]

private theorem slice_left {m : ℕ} (p q : Fin m → ℝ) (i : Fin m) :
    slice p q i (q i) = chain p q i.val := by
  simp [slice]

private theorem slice_right {m : ℕ} (p q : Fin m → ℝ) (i : Fin m) :
    slice p q i (p i) = chain p q (i.val + 1) := by
  ext j
  rw [slice_apply]
  change (if j.val < i.val then p j else if j = i then p i else q j) =
    (if j.val < i.val + 1 then p j else q j)
  by_cases hji : j = i
  · subst j
    simp
  by_cases hlt : j.val < i.val
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hge : ¬ j.val < i.val + 1 := by omega
    simp [hlt, hji, hge]

private theorem slice_mem {m : ℕ} {p q : Fin m → ℝ} {i : Fin m} {t : ℝ}
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : slice p q i t ∈ GeomDRSub.cube m := by
  intro j
  rw [slice_apply]
  split_ifs
  · exact hp j
  · exact ht
  · exact hq j

private theorem slice_le {m : ℕ} {p q r : Fin m → ℝ} {i : Fin m} {s t : ℝ}
    (hqr : ∀ j, q j ≤ r j) (hst : s ≤ t) : ∀ j, slice p q i s j ≤ slice p r i t j := by
  intro j
  rw [slice_apply, slice_apply]
  split_ifs
  · exact le_rfl
  · exact hst
  · exact hqr j

private theorem slice_add {m : ℕ} (p q : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    slice p q i t = slice p q i 0 + t • EuclideanSpace.single i 1 := by
  ext j
  simp only [slice_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private theorem slice_mvt {m : ℕ} {J : EuclideanSpace ℝ (Fin m) → ℝ}
    (hJ : GeomDRSub.IsDRSubmodular J) {p q : Fin m → ℝ} {i : Fin m} {a b : ℝ}
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ Ioo a b, GeomDRSub.pd J i (slice p q i t) =
      (J (slice p q i b) - J (slice p q i a)) / (b - a) := by
  let g := slice p q i
  have hg' (t : ℝ) : HasDerivAt g (EuclideanSpace.single i 1) t := by
    have heq : g = fun x => g 0 + x • EuclideanSpace.single i 1 :=
      funext (slice_add p q i)
    have ha := ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add (g 0)
    simp only [id_eq, one_smul] at ha
    rw [← heq] at ha
    exact ha
  have maps : MapsTo g (Icc (0 : ℝ) 1) (GeomDRSub.cube m) := fun _ hx => slice_mem hp hq hx
  refine exists_hasDerivAt_eq_slope (fun t => J (g t)) (fun t => GeomDRSub.pd J i (g t)) hab ?_ ?_
  · exact (hJ.1.continuousOn.comp (fun t _ => (hg' t).continuousAt.continuousWithinAt) maps).mono
      (Icc_subset_Icc ha hb)
  · intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have hgt := maps (Ioo_subset_Icc_self ht')
    have hdiff := (hJ.1.differentiableOn (by norm_num) _ hgt).hasFDerivWithinAt
    exact ((hdiff.comp_hasDerivWithinAt t (hg' t).hasDerivWithinAt maps)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Icc_self)

theorem solution {m : ℕ} (J : EuclideanSpace ℝ (Fin m) → ℝ) (hJ : GeomDRSub.IsDRSubmodular J)
    (p : Fin m → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (o : EuclideanSpace ℝ (Fin m)) (ho : o ∈ GeomDRSub.cube m) :
    let Pm : ℕ → EuclideanSpace ℝ (Fin m) := fun k => WithLp.toLp 2 (fun j => if j.val < k then p j else 0)
    let Pp : ℕ → EuclideanSpace ℝ (Fin m) := fun k => WithLp.toLp 2 (fun j => if j.val < k then p j else 1)
    let A : Fin m → ℝ := fun i => (J (Pm (i.val + 1)) - J (Pm i.val)) / p i
    let B : Fin m → ℝ := fun i => (J (Pp i.val) - J (Pp (i.val + 1))) / (1 - p i)
    J o ≤ J (WithLp.toLp 2 p) - ∑ i, p i * B i + ∑ i, ((1 - p i) * A i + p i * B i) * o i := by
  intro Pm Pp A B
  let C := chain p (fun j => o j)
  have hp' (j : Fin m) : p j ∈ Icc (0 : ℝ) 1 := ⟨(hp j).1.le, (hp j).2.le⟩
  have h0 (_ : Fin m) : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 (_ : Fin m) : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ho' (j : Fin m) : o j ∈ Icc (0 : ℝ) 1 := ho j
  have step (i : Fin m) : J (C i.val) - J (C (i.val + 1)) ≤
      ((1 - p i) * A i + p i * B i) * o i - p i * B i := by
    -- The two endpoint secants come from derivatives on ordered slices.
    obtain ⟨s, hs, hA⟩ := slice_mvt hJ (i := i) (q := fun _ => 0) hp' h0 le_rfl (hp i).2.le (hp i).1
    obtain ⟨t, ht, hB⟩ := slice_mvt hJ (i := i) (q := fun _ => 1) hp' h1 (hp i).1.le le_rfl (hp i).2
    rw [slice_right, slice_left, sub_zero] at hA
    rw [slice_left, slice_right] at hB
    change GeomDRSub.pd J i (slice p (fun _ => 0) i s) = A i at hA
    change GeomDRSub.pd J i (slice p (fun _ => 1) i t) = B i at hB
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (hp i).2.le⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(hp i).1.le.trans ht.1.le, ht.2.le⟩
    have hAB : B i ≤ A i := by
      rw [← hA, ← hB]
      exact hJ.2 _ (slice_mem hp' h0 hs') _ (slice_mem hp' h1 ht')
        (slice_le (fun _ => zero_le_one) (hs.2.le.trans ht.1.le)) i
    have upper : o i - p i ≥ 0 → J (C i.val) - J (C (i.val + 1)) ≤ (o i - p i) * A i := by
      intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · have he : o i = p i := by linarith
        have hC : C i.val = C (i.val + 1) := by
          dsimp only [C]
          rw [← slice_left p (fun j => o j) i, ← slice_right p (fun j => o j) i, he]
        simp [hC, he]
      have hpo : p i < o i := sub_pos.mp hlt
      obtain ⟨u, hu, hU⟩ := slice_mvt hJ (i := i) hp' ho' (hp i).1.le (ho' i).2 hpo
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(hp i).1.le.trans hu.1.le, hu.2.le.trans (ho' i).2⟩
      have hderiv : GeomDRSub.pd J i (slice p (fun j => o j) i u) ≤ A i := by
        rw [← hA]
        exact hJ.2 _ (slice_mem hp' h0 hs') _ (slice_mem hp' ho' hu')
          (slice_le (fun j => (ho' j).1) (hs.2.le.trans hu.1.le)) i
      rw [hU, slice_left, slice_right] at hderiv
      exact (div_le_iff₀ hlt).mp hderiv |>.trans_eq (mul_comm _ _)
    by_cases hpo : p i ≤ o i
    · have h := upper (sub_nonneg.mpr hpo)
      have hgap := mul_nonneg (mul_nonneg (hp i).1.le (sub_nonneg.mpr (ho' i).2)) (sub_nonneg.mpr hAB)
      nlinarith only [h, hgap]
    · have hop : o i < p i := lt_of_not_ge hpo
      obtain ⟨u, hu, hU⟩ := slice_mvt hJ (i := i) hp' ho' (ho' i).1 (hp i).2.le hop
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(ho' i).1.trans hu.1.le, hu.2.le.trans (hp i).2.le⟩
      have hderiv : B i ≤ GeomDRSub.pd J i (slice p (fun j => o j) i u) := by
        rw [← hB]
        exact hJ.2 _ (slice_mem hp' ho' hu') _ (slice_mem hp' h1 ht')
          (slice_le (fun j => (ho' j).2) (hu.2.le.trans ht.1.le)) i
      rw [hU, slice_right, slice_left] at hderiv
      have h := (le_div_iff₀ (sub_pos.mpr hop)).mp hderiv
      have hgap := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2.le) (ho' i).1) (sub_nonneg.mpr hAB)
      nlinarith only [h, hgap]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => step i)
  have htel : (∑ i : Fin m, (J (C i.val) - J (C (i.val + 1)))) = J (C 0) - J (C m) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => J (C k) - J (C (k + 1)))]
    exact Finset.sum_range_sub' (J ∘ C) m
  have hC0 : C 0 = o := by ext j; simp [C, chain]
  have hCm : C m = WithLp.toLp 2 p := by ext j; simp [C, chain]
  rw [htel, hC0, hCm, Finset.sum_sub_distrib] at hsum
  linarith only [hsum]
