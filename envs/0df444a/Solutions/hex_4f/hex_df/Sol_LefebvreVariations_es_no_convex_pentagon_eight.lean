-- Prove2me | solution 1 for LefebvreVariations.es_no_convex_pentagon_eight
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:21:18.736045+00:00
-- url     : https://prove2.me/submissions/be65da98-510a-43de-9afc-5950435a7162

import Mathlib

abbrev E8 := EuclideanSpace ℝ (Fin 2)

def esX : Fin 8 → ℤ := ![1, 0, 7, 4, 0, 4, 1, 6]
def esY : Fin 8 → ℤ := ![1, 7, 6, 3, 0, 2, 4, 0]

noncomputable def esPt (i : Fin 8) : E8 := WithLp.toLp 2 ![(esX i : ℝ), (esY i : ℝ)]

theorem esPt0 (i : Fin 8) : esPt i 0 = esX i := by simp [esPt]
theorem esPt1 (i : Fin 8) : esPt i 1 = esY i := by simp [esPt]

theorem esXY_inj : ∀ i j : Fin 8, esX i = esX j → esY i = esY j → i = j := by decide +kernel

theorem esPt_inj : Function.Injective esPt := by
  intro i j h
  have h0 := congrArg (fun x : E8 => x 0) h
  have h1 := congrArg (fun x : E8 => x 1) h
  simp only [esPt0, esPt1, Int.cast_inj] at h0 h1
  exact esXY_inj i j h0 h1

/-- Twice the signed area of the triangle `abc`. -/
def oR (a b c : E8) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def oZ (i j k : Fin 8) : ℤ :=
  (esX j - esX i) * (esY k - esY i) - (esY j - esY i) * (esX k - esX i)

theorem oR_pt (i j k : Fin 8) : oR (esPt i) (esPt j) (esPt k) = oZ i j k := by
  simp only [oR, oZ, esPt0, esPt1]; push_cast; ring

theorem oR_of_collinear {a b c : E8} (h : Collinear ℝ ({a, b, c} : Set E8)) : oR a b c = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp only [oR, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem mem_hull_of_inside {a b c p : E8}
    (h : (0 < oR a b p ∧ 0 < oR b c p ∧ 0 < oR c a p) ∨
      (oR a b p < 0 ∧ oR b c p < 0 ∧ oR c a p < 0)) :
    p ∈ convexHull ℝ ({a, b, c} : Set E8) := by
  have hD : oR a b c = oR a b p + oR b c p + oR c a p := by simp only [oR]; ring
  have hD0 : oR a b c ≠ 0 := by rw [hD]; rcases h with h | h <;> linarith
  have hw : ∀ i, 0 ≤ ![oR b c p / oR a b c, oR c a p / oR a b c, oR a b p / oR a b c] i := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      rcases h with h | h <;>
      first
      | exact div_nonneg (by linarith) (by rw [hD]; linarith)
      | exact div_nonneg_of_nonpos (by linarith) (by rw [hD]; linarith)
  have hsum : ∑ i, ![oR b c p / oR a b c, oR c a p / oR a b c, oR a b p / oR a b c] i = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    field_simp
    rw [hD]; ring
  have hm := (convex_convexHull ℝ ({a, b, c} : Set E8)).sum_mem (t := Finset.univ)
    (fun i _ => hw i) (by simpa using hsum)
    (z := ![a, b, c]) (fun i _ => by
      apply subset_convexHull
      fin_cases i <;> simp)
  convert hm using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  ext i
  fin_cases i <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    field_simp
    simp only [oR] at hD0 ⊢
    ring

theorem not_ci_of_inside {T : Finset E8} {a b c p : E8} (hp : p ∈ T) (ha : a ∈ T)
    (hb : b ∈ T) (hc : c ∈ T)
    (h : (0 < oR a b p ∧ 0 < oR b c p ∧ 0 < oR c a p) ∨
      (oR a b p < 0 ∧ oR b c p < 0 ∧ oR c a p < 0)) :
    ¬ ConvexIndependent ℝ ((↑) : (↑T : Set E8) → E8) := by
  intro hci
  have hpa : p ≠ a := by
    rintro rfl; simp only [oR, sub_self, mul_zero] at h
    rcases h with h | h <;> linarith [h.2.2]
  have hpb : p ≠ b := by
    rintro rfl; simp only [oR] at h
    rcases h with h | h <;> nlinarith [h.1]
  have hpc : p ≠ c := by
    rintro rfl; simp only [oR] at h
    rcases h with h | h <;> nlinarith [h.2.1]
  have hmem := hci ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Set (↑T : Set E8)) ⟨p, hp⟩ (by
    simpa [Set.image_insert_eq] using mem_hull_of_inside h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq] at hmem
  rcases hmem with h' | h' | h' <;> contradiction

theorem oZ_ne : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → oZ i j k ≠ 0 := by decide +kernel

def insideB (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Bool :=
  let (p, a, b, c) := q
  (decide (0 < oZ a b p) && decide (0 < oZ b c p) && decide (0 < oZ c a p)) ||
  (decide (oZ a b p < 0) && decide (oZ b c p < 0) && decide (oZ c a p < 0))

def esW : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2, 4), (3, 0, 2, 5), (6, 0, 1, 2), (3, 0, 2, 7), (5, 0, 1, 7), (0, 1, 3, 4),
   (6, 0, 1, 3), (0, 1, 4, 5), (0, 1, 4, 7), (0, 2, 4, 6), (5, 0, 2, 7), (0, 3, 4, 6),
   (5, 0, 3, 7), (0, 4, 5, 6), (3, 1, 2, 5), (6, 1, 2, 4), (3, 1, 2, 7), (5, 1, 4, 7),
   (5, 1, 6, 7), (6, 1, 3, 4), (3, 2, 4, 5), (3, 2, 4, 7), (3, 2, 5, 6), (5, 2, 4, 7),
   (5, 3, 4, 7)]

def cnt8 (b : Fin 8 → Bool) : ℕ :=
  (b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat + (b 4).toNat + (b 5).toNat +
    (b 6).toNat + (b 7).toNat

def good (b : Fin 8 → Bool) : Bool :=
  decide (cnt8 b ≠ 5) ||
    esW.any (fun q => b q.1 && b q.2.1 && b q.2.2.1 && b q.2.2.2 && insideB q)

theorem good_all' : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    good ![b0, b1, b2, b3, b4, b5, b6, b7] = true := by decide +kernel

theorem good_all (b : Fin 8 → Bool) : good b = true := by
  have := good_all' (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  convert this using 2
  funext i; fin_cases i <;> rfl

theorem solution :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 8 ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ T ⊆ S, T.card = 5 →
        ¬ ConvexIndependent ℝ ((↑) : (↑T : Set (EuclideanSpace ℝ (Fin 2))) →
          EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨Finset.univ.image esPt, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ esPt_inj]; rfl
  · intro a ha b hb c hc hab hbc hac hcol
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
    have h := oR_of_collinear hcol
    rw [oR_pt] at h
    exact oZ_ne i j k (fun e => hab (e ▸ rfl)) (fun e => hbc (e ▸ rfl)) (fun e => hac (e ▸ rfl))
      (by exact_mod_cast h)
  · intro T hT hcard
    have hTe : T = (Finset.univ.filter (fun i => esPt i ∈ T)).image esPt := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hT hx)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
    have hc5 : cnt8 (fun i => decide (esPt i ∈ T)) = 5 := by
      rw [hTe, Finset.card_image_of_injective _ esPt_inj, Finset.card_filter,
        Fin.sum_univ_eight] at hcard
      rw [← hcard]
      simp only [cnt8, Bool.toNat, Bool.cond_decide]
    have hg := good_all (fun i => decide (esPt i ∈ T))
    simp only [good, hc5, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨p, a, b, c⟩, -, ⟨⟨⟨⟨hp, ha⟩, hb⟩, hc⟩, hin⟩⟩ := hg
    apply not_ci_of_inside hp ha hb hc
    simp only [insideB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
    simp only [oR_pt, Int.cast_pos, Int.cast_lt_zero]
    simpa only [and_assoc] using hin
