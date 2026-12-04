-- Prove2me | solution 1 for ReverseLogisticsNEBS.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:24:34.28781+00:00
-- url     : https://prove2.me/submissions/053571ab-20c3-4fe0-a4e0-0fb50f7e052d

import Mathlib
import Definitions.hex_a1.hex_dc.Def_ReverseLogisticsNEBS_fPlus

open ReverseLogisticsNEBS

private lemma convex_monotone_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S x y : ℝ} (hS : ∀ z, f S ≤ f z) (hSx : S ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  rcases eq_or_lt_of_le hSx with rfl | hSlt
  · exact hS y
  · have hSy : 0 < y - S := by linarith
    set t : ℝ := (x - S) / (y - S)
    have ht_pos : 0 < t := div_pos (by linarith) hSy
    have ht_le : t ≤ 1 := (div_le_one hSy).mpr (by linarith)
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have hcomb : (1 - t) • S + t • y = x := by
      simp only [smul_eq_mul, t]
      field_simp [ne_of_gt hSy]
      ring
    have hconv := hf.2 (Set.mem_univ S) (Set.mem_univ y) h1t_nn (le_of_lt ht_pos) (by ring)
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hSx_le : f S ≤ f x := hS x
    nlinarith

private lemma convex_antitone_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S x y : ℝ} (hS : ∀ z, f S ≤ f z) (hxy : x ≤ y) (hyS : y ≤ S) : f y ≤ f x := by
  rcases eq_or_lt_of_le hyS with rfl | hySlt
  · exact hS x
  · have hSx : 0 < S - x := by linarith
    set t : ℝ := (S - y) / (S - x)
    have ht_pos : 0 < t := div_pos (by linarith) hSx
    have ht_le : t ≤ 1 := (div_le_one hSx).mpr (by linarith)
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have hcomb : (1 - t) • S + t • x = y := by
      simp only [smul_eq_mul, t]
      field_simp [ne_of_gt hSx]
      ring
    have hconv := hf.2 (Set.mem_univ S) (Set.mem_univ x) h1t_nn (le_of_lt ht_pos) (by ring)
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hSy_le : f S ≤ f y := hS y
    nlinarith

private lemma sInf_range_eq {f : ℝ → ℝ} {S : ℝ} (hS : ∀ z, f S ≤ f z) :
    sInf (Set.range f) = f S := by
  apply le_antisymm
  · exact csInf_le ⟨f S, by rintro _ ⟨z, rfl⟩; exact hS z⟩ ⟨S, rfl⟩
  · exact le_csInf ⟨f S, ⟨S, rfl⟩⟩ (by rintro _ ⟨z, rfl⟩; exact hS z)

private lemma fPlus_eq_max {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S : ℝ} (hS : ∀ z, f S ≤ f z) (x : ℝ) : fPlus f x = f (max x S) := by
  unfold fPlus
  rcases le_total x S with hxS | hSx
  · rw [max_eq_right hxS]
    apply le_antisymm
    · exact csInf_le ⟨f S, by rintro _ ⟨z, _, rfl⟩; exact hS z⟩ ⟨S, hxS, rfl⟩
    · exact le_csInf ⟨f S, ⟨S, hxS, rfl⟩⟩ (by rintro _ ⟨z, _, rfl⟩; exact hS z)
  · rw [max_eq_left hSx]
    apply le_antisymm
    · exact csInf_le ⟨f x, by rintro _ ⟨z, hz, rfl⟩; exact convex_monotone_right hf hS hSx hz⟩
        ⟨x, Set.mem_Ici.mpr le_rfl, rfl⟩
    · exact le_csInf ⟨f x, ⟨x, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact convex_monotone_right hf hS hSx hz)

private lemma fMinus_eq_min {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S : ℝ} (hS : ∀ z, f S ≤ f z) (y : ℝ) : fMinus f y = f (min y S) - f S := by
  unfold fMinus
  rw [sInf_range_eq hS]
  congr 1
  rcases le_total y S with hyS | hSy
  · rw [min_eq_left hyS]
    apply le_antisymm
    · exact csInf_le ⟨f y, by rintro _ ⟨z, hz, rfl⟩; exact convex_antitone_left hf hS hz hyS⟩
        ⟨y, Set.mem_Iic.mpr le_rfl, rfl⟩
    · exact le_csInf ⟨f y, ⟨y, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact convex_antitone_left hf hS hz hyS)
  · rw [min_eq_right hSy]
    apply le_antisymm
    · exact csInf_le ⟨f S, by rintro _ ⟨z, _, rfl⟩; exact hS z⟩ ⟨S, hSy, rfl⟩
    · exact le_csInf ⟨f S, ⟨S, hSy, rfl⟩⟩ (by rintro _ ⟨z, _, rfl⟩; exact hS z)

private lemma fMinus_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmin : HasMin f) :
    ConvexOn ℝ Set.univ (fMinus f) := by
  rcases hmin with ⟨S, hS⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [fMinus_eq_min hf hS, fMinus_eq_min hf hS, fMinus_eq_min hf hS]
  simp only [smul_eq_mul]
  have hmin_ge : a * min x S + b * min y S ≤ min (a * x + b * y) S := by
    apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left x S) ha)
        (mul_le_mul_of_nonneg_left (min_le_left y S) hb)
    · calc a * min x S + b * min y S ≤ a * S + b * S :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right x S) ha)
              (mul_le_mul_of_nonneg_left (min_le_right y S) hb)
        _ = (a + b) * S := by ring
        _ = S := by rw [hab, one_mul]
  have hanti := convex_antitone_left hf hS hmin_ge (min_le_right _ S)
  have hconv := hf.2 (Set.mem_univ (min x S)) (Set.mem_univ (min y S)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have h1 : f (min (a * x + b * y) S) ≤ a * f (min x S) + b * f (min y S) := hanti.trans hconv
  have hS_eq : (a + b) * f S = f S := by rw [hab, one_mul]
  linarith

private lemma karush_1d_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hmin : HasMin f) {a y b : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    fPlus f a + fMinus f b ≤ f y := by
  rcases hmin with ⟨S, hS⟩
  rw [fPlus_eq_max hf hS, fMinus_eq_min hf hS]
  rcases le_total a S with haS | hSa
  · rcases le_total b S with hbS | hSb
    · rw [max_eq_right haS, min_eq_left hbS]
      have := convex_antitone_left hf hS hyb hbS
      linarith
    · rw [max_eq_right haS, min_eq_right hSb]
      linarith [hS y]
  · have hSb : S ≤ b := hSa.trans (hay.trans hyb)
    rw [max_eq_left hSa, min_eq_right hSb]
    have := convex_monotone_right hf hS hSa hay
    linarith

private lemma karush_1d_attain {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S : ℝ} (hS : ∀ z, f S ≤ f z) {a b : ℝ} (hab : a ≤ b) :
    let y := max a (min S b)
    a ≤ y ∧ y ≤ b ∧ f y = fPlus f a + fMinus f b := by
  intro y
  have hay : a ≤ y := le_max_left _ _
  have hyb : y ≤ b := max_le hab (min_le_right _ _)
  refine ⟨hay, hyb, ?_⟩
  rw [fPlus_eq_max hf hS, fMinus_eq_min hf hS]
  rcases le_total a S with haS | hSa
  · rcases le_total S b with hSb | hbS
    · have hy : y = S := by
        dsimp only [y]; rw [min_eq_left hSb, max_eq_right haS]
      rw [hy, max_eq_right haS, min_eq_right hSb]; ring
    · have hy : y = b := by
        dsimp only [y]; rw [min_eq_right hbS, max_eq_right hab]
      rw [hy, max_eq_right haS, min_eq_left hbS]; ring
  · have hSb : S ≤ b := hSa.trans hab
    have hy : y = a := by
      dsimp only [y]; rw [min_eq_left hSb, max_eq_left hSa]
    rw [hy, max_eq_left hSa, min_eq_right hSb]; ring

private lemma karushW_convex {N : ℕ} (v : Fin N → ℝ → ℝ) (hv : ∀ j, ConvexOn ℝ Set.univ (v j))
    (hw : ∀ j : Fin N, HasMin (karushW v j.val)) :
    ∀ k (hk : k < N), ConvexOn ℝ Set.univ (karushW v k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hfun : karushW v 0 = v ⟨0, hk⟩ := by
      funext Y; simp [karushW, hk]
    rw [hfun]
    exact hv ⟨0, hk⟩
  | succ k ih =>
    intro hk
    have hk' : k < N := by omega
    have hfun : karushW v (k + 1) = fun Y => v ⟨k + 1, hk⟩ Y + fMinus (karushW v k) Y := by
      funext Y; simp [karushW, hk]
    rw [hfun]
    exact (hv ⟨k + 1, hk⟩).add (fMinus_convex (ih hk') (hw ⟨k, hk'⟩))

theorem solution {N : ℕ} (v : Fin N → ℝ → ℝ) (hv : ∀ j, ConvexOn ℝ Set.univ (v j))
    (hw : ∀ j : Fin N, HasMin (karushW v j.val)) (x : Fin N → ℝ) (hx : Monotone x) :
    (∀ n, n + 1 ≤ N → ∃ m₁ m₂ : ℝ,
      IsLeast ((fun y : Fin N → ℝ => ∑ j, v j (y j)) ''
        {y | ∀ j : Fin N, x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i}) m₁ ∧
      IsLeast ((fun y : Fin N → ℝ => ∑ j : Fin N,
          if j.val < n then 0 else if j.val = n then karushW v n (y j) else v j (y j)) ''
        {y | ∀ j : Fin N, n ≤ j.val → x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i}) m₂ ∧
      m₁ = (∑ j : Fin N, if j.val < n then fPlus (karushW v j.val) (x j) else 0) + m₂) ∧
    IsLeast ((fun y : Fin N → ℝ => ∑ j, v j (y j)) ''
        {y | ∀ j : Fin N, x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i})
      (∑ j : Fin N, fPlus (karushW v j.val) (x j)) := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨fun n hn => by omega, ?_⟩
    refine ⟨⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let obj (n : ℕ) (y : Fin N → ℝ) : ℝ :=
      ∑ j : Fin N, if j.val < n then 0 else if j.val = n then karushW v n (y j) else v j (y j)
    let feas (n : ℕ) : Set (Fin N → ℝ) :=
      {y | ∀ j : Fin N, n ≤ j.val → x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i}
    let val (n : ℕ) : ℝ :=
      ∑ j : Fin N, if n ≤ j.val then fPlus (karushW v j.val) (x j) else 0
    have hobj0 : ∀ y, obj 0 y = ∑ j, v j (y j) := fun y => by
      dsimp only [obj]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val = 0
      · simp [hj, karushW, hNpos]
        congr 1
        exact Fin.ext hj.symm
      · simp [hj]
    have hfeas0 : feas 0 = {y | ∀ j : Fin N, x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i} := by
      ext y; simp [feas]
    have hval0 : val 0 = ∑ j : Fin N, fPlus (karushW v j.val) (x j) := by
      simp [val]
    have hstep_lb : ∀ n (hn : n + 1 < N) (y : Fin N → ℝ), y ∈ feas n →
        fPlus (karushW v n) (x ⟨n, by omega⟩) + obj (n + 1) y ≤ obj n y := by
      intro n hn y hy
      have hne : (⟨n, by omega⟩ : Fin N) ≠ ⟨n + 1, hn⟩ := by
        intro h; have hval : n = n + 1 := congrArg Fin.val h; omega
      have hyn := hy ⟨n, by omega⟩ le_rfl
      have h1d := karush_1d_le (karushW_convex v hv hw n (by omega)) (hw ⟨n, by omega⟩)
        hyn.1 (hyn.2 ⟨n + 1, hn⟩ rfl)
      have hw_succ : karushW v (n + 1) (y ⟨n + 1, hn⟩) =
          v ⟨n + 1, hn⟩ (y ⟨n + 1, hn⟩) + fMinus (karushW v n) (y ⟨n + 1, hn⟩) := by
        simp [karushW, hn]
      have hdiff : obj n y - obj (n + 1) y =
          karushW v n (y ⟨n, by omega⟩) - fMinus (karushW v n) (y ⟨n + 1, hn⟩) := by
        dsimp only [obj]
        rw [← Finset.sum_sub_distrib]
        have hpair : ∑ j : Fin N, ((if j.val < n then 0 else if j.val = n then karushW v n (y j) else v j (y j)) -
            (if j.val < n + 1 then 0 else if j.val = n + 1 then karushW v (n + 1) (y j) else v j (y j))) =
            ∑ j ∈ ({⟨n, by omega⟩, ⟨n + 1, hn⟩} : Finset (Fin N)),
              ((if j.val < n then 0 else if j.val = n then karushW v n (y j) else v j (y j)) -
               (if j.val < n + 1 then 0 else if j.val = n + 1 then karushW v (n + 1) (y j) else v j (y j))) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : j.val ≠ n := fun h => hj.1 (Fin.ext h)
          have h2 : j.val ≠ n + 1 := fun h => hj.2 (Fin.ext h)
          by_cases hlt : j.val < n
          · have hlt' : j.val < n + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ j.val < n + 1 := by omega
            simp [hlt, hlt', h1, h2]
        rw [hpair, Finset.sum_pair hne]
        simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one, sub_zero,
          show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, hw_succ]
        ring
      linarith
    have hmain : ∀ k, k < N → IsLeast (obj (N - 1 - k) '' feas (N - 1 - k)) (val (N - 1 - k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        set n := N - 1
        have hn : n < N := by omega
        rcases hw ⟨n, hn⟩ with ⟨Sn, hSn⟩
        have hobj_n : ∀ y, obj n y = karushW v n (y ⟨n, hn⟩) := fun y => by
          dsimp only [obj]
          rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro j _ hj
            have hlt : j.val < n := by
              have : j.val ≠ n := fun h => hj (Fin.ext h)
              omega
            simp [hlt]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hval_n : val n = fPlus (karushW v n) (x ⟨n, hn⟩) := by
          dsimp only [val]
          rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro j _ hj
            have hlt : ¬ n ≤ j.val := by
              have : j.val ≠ n := fun h => hj (Fin.ext h)
              omega
            simp [hlt]
          · intro h; exact absurd (Finset.mem_univ _) h
        constructor
        · refine ⟨fun _ => max (x ⟨n, hn⟩) Sn, ?_, ?_⟩
          · intro j hj
            have hjn : j = ⟨n, hn⟩ := Fin.ext (show j.val = n by omega)
            subst hjn
            exact ⟨le_max_left _ _, fun i hi => by omega⟩
          · dsimp only; rw [hobj_n, hval_n, fPlus_eq_max (karushW_convex v hv hw n hn) hSn]
        · rintro _ ⟨y, hy, rfl⟩
          dsimp only; rw [hobj_n, hval_n]
          have hxy : x ⟨n, hn⟩ ≤ y ⟨n, hn⟩ := (hy ⟨n, hn⟩ le_rfl).1
          rw [fPlus_eq_max (karushW_convex v hv hw n hn) hSn]
          rcases le_total (x ⟨n, hn⟩) Sn with hxS | hSx
          · rw [max_eq_right hxS]; exact hSn _
          · rw [max_eq_left hSx]
            exact convex_monotone_right (karushW_convex v hv hw n hn) hSn hSx hxy
      | succ k ih =>
        intro hk
        set n := N - 1 - (k + 1)
        have hn1 : n + 1 = N - 1 - k := by omega
        have hnlt : n + 1 < N := by omega
        have hih : IsLeast (obj (n + 1) '' feas (n + 1)) (val (n + 1)) := by
          rw [hn1]; exact ih (by omega)
        have hval_split : val n = fPlus (karushW v n) (x ⟨n, by omega⟩) + val (n + 1) := by
          have hdiff : val n - val (n + 1) = fPlus (karushW v n) (x ⟨n, by omega⟩) := by
            dsimp only [val]
            rw [← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single ⟨n, by omega⟩]
            · simp
            · intro j _ hj
              have hne : j.val ≠ n := fun h => hj (Fin.ext h)
              by_cases hle : n ≤ j.val
              · have hle' : n + 1 ≤ j.val := by omega
                simp [hle, hle']
              · have hle' : ¬ n + 1 ≤ j.val := by omega
                simp [hle, hle']
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
        constructor
        · rcases hih.1 with ⟨y, hy_feas, hy_obj⟩
          rcases hw ⟨n, by omega⟩ with ⟨Sn, hSn⟩
          have hx_le : x ⟨n, by omega⟩ ≤ y ⟨n + 1, hnlt⟩ :=
            (hx (show (⟨n, by omega⟩ : Fin N) ≤ ⟨n + 1, hnlt⟩ from by simp)).trans
              (hy_feas ⟨n + 1, hnlt⟩ le_rfl).1
          have hatt := karush_1d_attain (karushW_convex v hv hw n (by omega)) hSn hx_le
          let y' : Fin N → ℝ := fun j =>
            if j.val = n then max (x ⟨n, by omega⟩) (min Sn (y ⟨n + 1, hnlt⟩)) else y j
          have hy'_feas : y' ∈ feas n := by
            intro j hj
            by_cases hjn : j.val = n
            · have hj_eq : j = ⟨n, by omega⟩ := Fin.ext hjn
              rw [hj_eq]
              refine ⟨by simp [y', hatt.1], fun i hi => ?_⟩
              have hi_val : i.val = n + 1 := hi
              have hi_eq : i = ⟨n + 1, hnlt⟩ := Fin.ext hi_val
              rw [hi_eq]
              simp only [y', ↓reduceIte, show n + 1 ≠ n by omega]
              exact hatt.2.1
            · have hj1 : n + 1 ≤ j.val := by omega
              have hjy := hy_feas j hj1
              refine ⟨by simp [y', hjn, hjy.1], fun i hi => ?_⟩
              have hi_ne : i.val ≠ n := by omega
              simp only [y', hjn, hi_ne, ↓reduceIte]
              exact hjy.2 i hi
          have hy'_obj : obj n y' = val n := by
            have hobj1_eq : obj (n + 1) y' = obj (n + 1) y := by
              dsimp only [obj]
              apply Finset.sum_congr rfl
              intro j _
              by_cases hlt : j.val < n + 1
              · simp [hlt]
              · have hne : j.val ≠ n := by omega
                simp [hlt, y', hne]
            have hne : (⟨n, by omega⟩ : Fin N) ≠ ⟨n + 1, hnlt⟩ := by
              intro h; have hval : n = n + 1 := congrArg Fin.val h; omega
            have hw_succ : karushW v (n + 1) (y' ⟨n + 1, hnlt⟩) =
                v ⟨n + 1, hnlt⟩ (y' ⟨n + 1, hnlt⟩) + fMinus (karushW v n) (y' ⟨n + 1, hnlt⟩) := by
              simp [karushW, hnlt]
            have hdiff : obj n y' - obj (n + 1) y' =
                karushW v n (y' ⟨n, by omega⟩) - fMinus (karushW v n) (y' ⟨n + 1, hnlt⟩) := by
              dsimp only [obj]
              rw [← Finset.sum_sub_distrib]
              have hpair : ∑ j : Fin N, ((if j.val < n then 0 else if j.val = n then karushW v n (y' j) else v j (y' j)) -
                  (if j.val < n + 1 then 0 else if j.val = n + 1 then karushW v (n + 1) (y' j) else v j (y' j))) =
                  ∑ j ∈ ({⟨n, by omega⟩, ⟨n + 1, hnlt⟩} : Finset (Fin N)),
                    ((if j.val < n then 0 else if j.val = n then karushW v n (y' j) else v j (y' j)) -
                     (if j.val < n + 1 then 0 else if j.val = n + 1 then karushW v (n + 1) (y' j) else v j (y' j))) := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro j _ hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                have h1 : j.val ≠ n := fun h => hj.1 (Fin.ext h)
                have h2 : j.val ≠ n + 1 := fun h => hj.2 (Fin.ext h)
                by_cases hlt : j.val < n
                · have hlt' : j.val < n + 1 := by omega
                  simp [hlt, hlt']
                · have hlt' : ¬ j.val < n + 1 := by omega
                  simp [hlt, hlt', h1, h2]
              rw [hpair, Finset.sum_pair hne]
              simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one, sub_zero,
                show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, hw_succ]
              ring
            have hy'_n : y' ⟨n, by omega⟩ = max (x ⟨n, by omega⟩) (min Sn (y ⟨n + 1, hnlt⟩)) := by
              simp [y']
            have hy'_n1 : y' ⟨n + 1, hnlt⟩ = y ⟨n + 1, hnlt⟩ := by
              simp [y']
            rw [hy'_n, hy'_n1, hatt.2.2] at hdiff
            linarith
          exact ⟨y', hy'_feas, hy'_obj⟩
        · rintro _ ⟨y, hy_feas, rfl⟩
          have hy_feas1 : y ∈ feas (n + 1) := fun j hj => hy_feas j (by omega)
          have hlb1 : val (n + 1) ≤ obj (n + 1) y := hih.2 ⟨y, hy_feas1, rfl⟩
          have hlb2 := hstep_lb n hnlt y hy_feas
          linarith
    have hleast_all : ∀ n, n + 1 ≤ N → IsLeast (obj n '' feas n) (val n) := by
      intro n hn
      have hEq : N - 1 - (N - 1 - n) = n := by omega
      rw [← hEq]
      exact hmain (N - 1 - n) (by omega)
    have hleast0 : IsLeast ((fun y : Fin N → ℝ => ∑ j, v j (y j)) ''
        {y | ∀ j : Fin N, x j ≤ y j ∧ ∀ i : Fin N, i.val = j.val + 1 → y j ≤ y i})
        (∑ j : Fin N, fPlus (karushW v j.val) (x j)) := by
      have h0 := hleast_all 0 (by omega)
      have hfun_eq : obj 0 = fun y : Fin N → ℝ => ∑ j, v j (y j) := funext hobj0
      rwa [hfun_eq, hfeas0, hval0] at h0
    refine ⟨?_, hleast0⟩
    intro n hn
    refine ⟨∑ j : Fin N, fPlus (karushW v j.val) (x j), val n, hleast0, hleast_all n hn, ?_⟩
    dsimp only [val]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hlt : j.val < n
    · have hge : ¬ n ≤ j.val := by omega
      simp [hlt, hge]
    · have hge : n ≤ j.val := by omega
      simp [hlt, hge]
