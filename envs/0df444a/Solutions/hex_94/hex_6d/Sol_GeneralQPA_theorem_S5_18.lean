-- Prove2me | solution 1 for GeneralQPA.theorem_S5_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:47:48.883506+00:00
-- url     : https://prove2.me/submissions/b73497a8-249f-4072-84d2-06a14e4ff3d8

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S518

variable {d : ℕ}

lemma mem_skewCells (lam ν : YD d) (a b : ℤ) :
    (a, b) ∈ skewCells lam ν ↔ ∃ i : Fin d, ((i : ℕ) : ℤ) = a ∧ ν i < b ∧ b ≤ lam i := by
  unfold skewCells
  simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_Ioc, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨i, h3, h4 ▸ h1, h4 ▸ h2⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, b, ⟨h2, h3⟩, h1, rfl⟩

/-- grid columns -/
abbrev col (M : ℕ) := Fin (M + 1)

/-- the extension of a filling of the skew shape to the whole grid -/
noncomputable def ext (M : ℕ) (lam ν : YD d) (w : skewCells lam ν → Fin d) :
    Fin d × col M → ℤ := fun g =>
  if h : ν g.1 < ((g.2 : ℕ) : ℤ) ∧ ((g.2 : ℕ) : ℤ) ≤ lam g.1 then
    ((w ⟨(((g.1 : ℕ) : ℤ), ((g.2 : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨g.1, rfl, h.1, h.2⟩⟩ :
      ℕ) : ℤ)
  else if ((g.2 : ℕ) : ℤ) ≤ ν g.1 then ((g.1 : ℕ) : ℤ) - d else (d : ℤ) + ((g.1 : ℕ) : ℤ)

/-- the characterising predicate of extended fillings -/
def Q (M : ℕ) (lam ν : YD d) (E : Fin d × col M → ℤ) : Prop :=
  (∀ g : Fin d × col M, ((g.2 : ℕ) : ℤ) ≤ ν g.1 → E g = ((g.1 : ℕ) : ℤ) - d) ∧
  (∀ g : Fin d × col M, lam g.1 < ((g.2 : ℕ) : ℤ) → E g = (d : ℤ) + ((g.1 : ℕ) : ℤ)) ∧
  (∀ g : Fin d × col M, ν g.1 < ((g.2 : ℕ) : ℤ) → ((g.2 : ℕ) : ℤ) ≤ lam g.1 →
    0 ≤ E g ∧ E g < d) ∧
  (∀ (i : Fin d) (j j' : col M), (j' : ℕ) = j + 1 → E (i, j) ≤ E (i, j')) ∧
  (∀ (i i' : Fin d) (j : col M), (i' : ℕ) = i + 1 → E (i, j) < E (i', j))

lemma Q_bounds (M : ℕ) (lam ν : YD d) (hnl : ∀ i, ν i ≤ lam i) (E : Fin d × col M → ℤ)
    (hQ : Q M lam ν E) (g : Fin d × col M) :
    ((g.1 : ℕ) : ℤ) - d ≤ E g ∧ E g ≤ (d : ℤ) + ((g.1 : ℕ) : ℤ) := by
  obtain ⟨hl, hr, hm, -, -⟩ := hQ
  have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
  have hi0 : (0 : ℤ) ≤ ((g.1 : ℕ) : ℤ) := by positivity
  by_cases h1 : ((g.2 : ℕ) : ℤ) ≤ ν g.1
  · rw [hl g h1]; constructor <;> omega
  · by_cases h2 : lam g.1 < ((g.2 : ℕ) : ℤ)
    · rw [hr g h2]; constructor <;> omega
    · have := hm g (by omega) (by omega)
      constructor <;> omega

end S518

namespace S518

variable {d : ℕ}

section
variable (M : ℕ) (lam ν : YD d) (hl : Antitone lam) (hn : Antitone ν) (hnl : ∀ i, ν i ≤ lam i)
  (w : skewCells lam ν → Fin d)

lemma ext_left (g : Fin d × col M) (h : ((g.2 : ℕ) : ℤ) ≤ ν g.1) :
    ext M lam ν w g = ((g.1 : ℕ) : ℤ) - d := by
  unfold ext
  rw [dif_neg (by intro h'; exact absurd h'.1 (not_lt.mpr h)), if_pos h]

include hnl in
lemma ext_right (g : Fin d × col M) (h : lam g.1 < ((g.2 : ℕ) : ℤ)) :
    ext M lam ν w g = (d : ℤ) + ((g.1 : ℕ) : ℤ) := by
  unfold ext
  rw [dif_neg (by intro h'; exact absurd h'.2 (not_le.mpr h)),
    if_neg (by have := hnl g.1; omega)]

lemma ext_mid (g : Fin d × col M) (h1 : ν g.1 < ((g.2 : ℕ) : ℤ)) (h2 : ((g.2 : ℕ) : ℤ) ≤ lam g.1) :
    ext M lam ν w g = ((w ⟨(((g.1 : ℕ) : ℤ), ((g.2 : ℕ) : ℤ)),
      (mem_skewCells lam ν _ _).mpr ⟨g.1, rfl, h1, h2⟩⟩ : ℕ) : ℤ) := by
  unfold ext
  rw [dif_pos ⟨h1, h2⟩]

include hl hn hnl in
lemma ext_Q (hw : IsGWT (skewCells lam ν) w) : Q M lam ν (ext M lam ν w) := by
  have h3 : ∀ g : Fin d × col M, ν g.1 < ((g.2 : ℕ) : ℤ) → ((g.2 : ℕ) : ℤ) ≤ lam g.1 →
      0 ≤ ext M lam ν w g ∧ ext M lam ν w g < d := by
    intro g h1 h2
    rw [ext_mid M lam ν w g h1 h2]
    constructor
    · positivity
    · exact_mod_cast (w _).isLt
  have hQ3 : (∀ g : Fin d × col M, ((g.2 : ℕ) : ℤ) ≤ ν g.1 → ext M lam ν w g = ((g.1 : ℕ) : ℤ) - d) ∧
      (∀ g : Fin d × col M, lam g.1 < ((g.2 : ℕ) : ℤ) → ext M lam ν w g = (d : ℤ) + ((g.1 : ℕ) : ℤ)) :=
    ⟨fun g h => ext_left M lam ν w g h, fun g h => ext_right M lam ν hnl w g h⟩
  -- general bounds
  have hb : ∀ g : Fin d × col M, ((g.1 : ℕ) : ℤ) - d ≤ ext M lam ν w g ∧
      ext M lam ν w g ≤ (d : ℤ) + ((g.1 : ℕ) : ℤ) := by
    intro g
    have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
    have hi0 : (0 : ℤ) ≤ ((g.1 : ℕ) : ℤ) := by positivity
    by_cases h1 : ((g.2 : ℕ) : ℤ) ≤ ν g.1
    · rw [hQ3.1 g h1]; constructor <;> omega
    · by_cases h2 : lam g.1 < ((g.2 : ℕ) : ℤ)
      · rw [hQ3.2 g h2]; constructor <;> omega
      · have := h3 g (by omega) (by omega)
        constructor <;> omega
  refine ⟨hQ3.1, hQ3.2, h3, ?_, ?_⟩
  · -- rows weakly increase
    intro i j j' hj
    have hj' : ((j' : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 := by rw [hj]; push_cast; ring
    have hi : ((i : ℕ) : ℤ) < d := by exact_mod_cast i.isLt
    have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    by_cases h1 : ((j : ℕ) : ℤ) ≤ ν i
    · rw [hQ3.1 (i, j) h1]
      have := (hb (i, j')).1
      exact this
    · by_cases h2 : lam i < ((j : ℕ) : ℤ)
      · rw [hQ3.2 (i, j) h2, hQ3.2 (i, j') (by simp only; omega)]
      · -- middle at j
        by_cases h4 : lam i < ((j' : ℕ) : ℤ)
        · rw [hQ3.2 (i, j') h4]
          have := (h3 (i, j) (by simp only; omega) (by simp only; omega)).2
          omega
        · rw [ext_mid M lam ν w (i, j) (by simp only; omega) (by simp only; omega),
            ext_mid M lam ν w (i, j') (by simp only; omega) (by simp only; omega)]
          have := hw.1 ⟨(((i : ℕ) : ℤ), ((j : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨i, rfl, by omega, by omega⟩⟩
            ⟨(((i : ℕ) : ℤ), ((j' : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨i, rfl, by omega, by omega⟩⟩
            rfl hj'
          exact_mod_cast this
  · -- columns strictly increase
    intro i i' j hi'
    have hii : ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 := by rw [hi']; push_cast; ring
    have hlt : i < i' := by simp only [Fin.lt_iff_val_lt_val]; omega
    have hli : lam i' ≤ lam i := hl hlt.le
    have hni : ν i' ≤ ν i := hn hlt.le
    have hdi : ((i' : ℕ) : ℤ) < d := by exact_mod_cast i'.isLt
    by_cases h1 : ((j : ℕ) : ℤ) ≤ ν i
    · rw [hQ3.1 (i, j) h1]
      have := (hb (i', j)).1
      simp only at this ⊢
      omega
    · by_cases h2 : lam i < ((j : ℕ) : ℤ)
      · rw [hQ3.2 (i, j) h2, hQ3.2 (i', j) (by simp only; omega)]
        simp only; omega
      · -- middle at (i, j)
        have hm := h3 (i, j) (by simp only; omega) (by simp only; omega)
        by_cases h4 : lam i' < ((j : ℕ) : ℤ)
        · rw [hQ3.2 (i', j) h4]
          simp only at hm ⊢
          omega
        · rw [ext_mid M lam ν w (i, j) (by simp only; omega) (by simp only; omega),
            ext_mid M lam ν w (i', j) (by simp only; omega) (by simp only; omega)]
          have := hw.2 ⟨(((i : ℕ) : ℤ), ((j : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨i, rfl, by omega, by omega⟩⟩
            ⟨(((i' : ℕ) : ℤ), ((j : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨i', rfl, by omega, by omega⟩⟩
            rfl hii
          exact_mod_cast this

end

end S518

namespace S518

variable {d : ℕ}

lemma Q_inf (M : ℕ) (l1 l2 n1 n2 : YD d) (h1 : ∀ i, n1 i ≤ l1 i) (h2 : ∀ i, n2 i ≤ l2 i)
    (E1 E2 : Fin d × col M → ℤ) (hE1 : Q M l1 n1 E1) (hE2 : Q M l2 n2 E2) :
    Q M (fun i => max (l1 i) (l2 i)) (fun i => max (n1 i) (n2 i)) (E1 ⊓ E2) := by
  have b1 := Q_bounds M l1 n1 h1 E1 hE1
  have b2 := Q_bounds M l2 n2 h2 E2 hE2
  obtain ⟨l1L, l1R, l1M, l1row, l1col⟩ := hE1
  obtain ⟨l2L, l2R, l2M, l2row, l2col⟩ := hE2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Pi.inf_apply]
    have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
    rcases le_max_iff.mp hg with h | h
    · rw [l1L g h]; have := (b2 g).1; omega
    · rw [l2L g h]; have := (b1 g).1; omega
  · intro g hg
    simp only [Pi.inf_apply]
    rw [l1R g (lt_of_le_of_lt (le_max_left _ _) hg), l2R g (lt_of_le_of_lt (le_max_right _ _) hg)]
    simp
  · intro g hg1 hg2
    simp only [Pi.inf_apply]
    have hn1 : n1 g.1 < ((g.2 : ℕ) : ℤ) := lt_of_le_of_lt (le_max_left _ _) hg1
    have hn2 : n2 g.1 < ((g.2 : ℕ) : ℤ) := lt_of_le_of_lt (le_max_right _ _) hg1
    have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
    -- both values are ≥ 0
    have p1 : 0 ≤ E1 g := by
      by_cases hr : l1 g.1 < ((g.2 : ℕ) : ℤ)
      · rw [l1R g hr]; positivity
      · exact (l1M g hn1 (not_lt.mp hr)).1
    have p2 : 0 ≤ E2 g := by
      by_cases hr : l2 g.1 < ((g.2 : ℕ) : ℤ)
      · rw [l2R g hr]; positivity
      · exact (l2M g hn2 (not_lt.mp hr)).1
    constructor
    · exact le_min p1 p2
    · rcases le_max_iff.mp hg2 with h | h
      · exact lt_of_le_of_lt (min_le_left _ _) (l1M g hn1 h).2
      · exact lt_of_le_of_lt (min_le_right _ _) (l2M g hn2 h).2
  · intro i j j' hj
    simp only [Pi.inf_apply]
    exact min_le_min (l1row i j j' hj) (l2row i j j' hj)
  · intro i i' j hi
    simp only [Pi.inf_apply]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (l1col i i' j hi))
      (lt_of_le_of_lt (min_le_right _ _) (l2col i i' j hi))

lemma Q_sup (M : ℕ) (l1 l2 n1 n2 : YD d) (h1 : ∀ i, n1 i ≤ l1 i) (h2 : ∀ i, n2 i ≤ l2 i)
    (E1 E2 : Fin d × col M → ℤ) (hE1 : Q M l1 n1 E1) (hE2 : Q M l2 n2 E2) :
    Q M (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)) (E1 ⊔ E2) := by
  have b1 := Q_bounds M l1 n1 h1 E1 hE1
  have b2 := Q_bounds M l2 n2 h2 E2 hE2
  obtain ⟨l1L, l1R, l1M, l1row, l1col⟩ := hE1
  obtain ⟨l2L, l2R, l2M, l2row, l2col⟩ := hE2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Pi.sup_apply]
    rw [l1L g (le_trans hg (min_le_left _ _)), l2L g (le_trans hg (min_le_right _ _))]
    simp
  · intro g hg
    simp only [Pi.sup_apply]
    rcases min_lt_iff.mp hg with h | h
    · rw [l1R g h]; have := (b2 g).2; omega
    · rw [l2R g h]; have := (b1 g).2; omega
  · intro g hg1 hg2
    simp only [Pi.sup_apply]
    have hl1 : ((g.2 : ℕ) : ℤ) ≤ l1 g.1 := le_trans hg2 (min_le_left _ _)
    have hl2 : ((g.2 : ℕ) : ℤ) ≤ l2 g.1 := le_trans hg2 (min_le_right _ _)
    have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
    have q1 : E1 g < d := by
      by_cases hl : ((g.2 : ℕ) : ℤ) ≤ n1 g.1
      · rw [l1L g hl]; omega
      · exact (l1M g (not_le.mp hl) hl1).2
    have q2 : E2 g < d := by
      by_cases hl : ((g.2 : ℕ) : ℤ) ≤ n2 g.1
      · rw [l2L g hl]; omega
      · exact (l2M g (not_le.mp hl) hl2).2
    constructor
    · rcases min_lt_iff.mp hg1 with h | h
      · exact le_trans (l1M g h hl1).1 (le_max_left _ _)
      · exact le_trans (l2M g h hl2).1 (le_max_right _ _)
    · exact max_lt q1 q2
  · intro i j j' hj
    simp only [Pi.sup_apply]
    exact max_le_max (l1row i j j' hj) (l2row i j j' hj)
  · intro i i' j hi
    simp only [Pi.sup_apply]
    exact max_lt (lt_of_lt_of_le (l1col i i' j hi) (le_max_left _ _))
      (lt_of_lt_of_le (l2col i i' j hi) (le_max_right _ _))

end S518

namespace S518

variable {d : ℕ}

/-- the restriction of a grid function to the skew shape -/
noncomputable def res (M : ℕ) (lam ν : YD d) (E : Fin d × col M → ℤ) : skewCells lam ν → Fin d :=
  fun b =>
    have hb : ∃ i : Fin d, ((i : ℕ) : ℤ) = b.1.1 ∧ ν i < b.1.2 ∧ b.1.2 ≤ lam i :=
      (mem_skewCells lam ν b.1.1 b.1.2).mp b.2
    ⟨min (E (Classical.choose hb, ⟨min b.1.2.toNat M, by omega⟩)).toNat (d - 1),
      by have := (Classical.choose hb).isLt; omega⟩

lemma res_val (M : ℕ) (lam ν : YD d) (hn0 : ∀ i, 0 ≤ ν i) (hM : ∀ i, lam i ≤ M)
    (E : Fin d × col M → ℤ) (b : skewCells lam ν) (i : Fin d) (j : col M)
    (hi : ((i : ℕ) : ℤ) = b.1.1) (hj : ((j : ℕ) : ℤ) = b.1.2) :
    ((res M lam ν E b : Fin d) : ℕ) = min (E (i, j)).toNat (d - 1) := by
  unfold res
  simp only
  have hb : ∃ i : Fin d, ((i : ℕ) : ℤ) = b.1.1 ∧ ν i < b.1.2 ∧ b.1.2 ≤ lam i :=
    (mem_skewCells lam ν b.1.1 b.1.2).mp b.2
  have hc := Classical.choose_spec hb
  have e1 : Classical.choose hb = i := by
    apply Fin.ext
    have := hc.1
    omega
  have e2 : (⟨min b.1.2.toNat M, by omega⟩ : col M) = j := by
    apply Fin.ext
    simp only
    have := j.isLt
    omega
  rw [e1, e2]

section
variable (M : ℕ) (lam ν : YD d) (hl : Antitone lam) (hn : Antitone ν) (hnl : ∀ i, ν i ≤ lam i)
  (hn0 : ∀ i, 0 ≤ ν i) (hM : ∀ i, lam i ≤ M)

/-- unpack a box of the skew shape into grid coordinates -/
lemma box_coords (b : skewCells lam ν) (hn0 : ∀ i, 0 ≤ ν i) (hM : ∀ i, lam i ≤ M) :
    ∃ (i : Fin d) (j : col M), ((i : ℕ) : ℤ) = b.1.1 ∧ ((j : ℕ) : ℤ) = b.1.2 ∧
      ν i < ((j : ℕ) : ℤ) ∧ ((j : ℕ) : ℤ) ≤ lam i := by
  obtain ⟨i, h1, h2, h3⟩ := (mem_skewCells lam ν b.1.1 b.1.2).mp b.2
  have h0 := hn0 i
  have hMi := hM i
  refine ⟨i, ⟨b.1.2.toNat, by omega⟩, h1, by simp only; omega, by simp only; omega,
    by simp only; omega⟩

include hn0 hM in
lemma res_ext (w : skewCells lam ν → Fin d) : res M lam ν (ext M lam ν w) = w := by
  funext b
  obtain ⟨i, j, hi, hj, h1, h2⟩ := box_coords M lam ν b hn0 hM
  apply Fin.ext
  rw [res_val M lam ν hn0 hM _ b i j hi hj, ext_mid M lam ν w (i, j) h1 h2]
  have hb : (⟨(((i : ℕ) : ℤ), ((j : ℕ) : ℤ)), (mem_skewCells lam ν _ _).mpr ⟨i, rfl, h1, h2⟩⟩ :
      skewCells lam ν) = b := by
    apply Subtype.ext
    simp only
    rw [hi, hj]
  rw [hb]
  have := (w b).isLt
  simp only [Int.toNat_natCast]
  omega

include hnl hn0 hM in
lemma ext_res (E : Fin d × col M → ℤ) (hQ : Q M lam ν E) : ext M lam ν (res M lam ν E) = E := by
  funext g
  obtain ⟨hL, hR, hMid, -, -⟩ := hQ
  by_cases h1 : ((g.2 : ℕ) : ℤ) ≤ ν g.1
  · rw [ext_left M lam ν _ g h1, hL g h1]
  · by_cases h2 : lam g.1 < ((g.2 : ℕ) : ℤ)
    · rw [ext_right M lam ν hnl _ g h2, hR g h2]
    · have h1' : ν g.1 < ((g.2 : ℕ) : ℤ) := by omega
      have h2' : ((g.2 : ℕ) : ℤ) ≤ lam g.1 := by omega
      rw [ext_mid M lam ν _ g h1' h2']
      rw [res_val M lam ν hn0 hM E _ g.1 g.2 rfl rfl]
      have hg : ((g.1, g.2) : Fin d × col M) = g := rfl
      rw [hg]
      have := hMid g h1' h2'
      have hd : 0 < d := Fin.pos g.1
      omega

include hnl hn0 hM in
lemma res_gwt (E : Fin d × col M → ℤ) (hQ : Q M lam ν E) : IsGWT (skewCells lam ν) (res M lam ν E) := by
  obtain ⟨hL, hR, hMid, hrow, hcol⟩ := hQ
  constructor
  · intro a b hab hab2
    obtain ⟨i, j, hi, hj, h1, h2⟩ := box_coords M lam ν a hn0 hM
    obtain ⟨i', j', hi', hj', h1', h2'⟩ := box_coords M lam ν b hn0 hM
    have hii : i = i' := Fin.ext (by omega)
    subst hii
    rw [Fin.le_iff_val_le_val, res_val M lam ν hn0 hM E a i j hi hj,
      res_val M lam ν hn0 hM E b i j' hi' hj']
    have := hrow i j j' (by omega)
    have m1 := hMid (i, j) h1 h2
    have m2 := hMid (i, j') h1' h2'
    omega
  · intro a b hab hab2
    obtain ⟨i, j, hi, hj, h1, h2⟩ := box_coords M lam ν a hn0 hM
    obtain ⟨i', j', hi', hj', h1', h2'⟩ := box_coords M lam ν b hn0 hM
    have hjj : j = j' := Fin.ext (by omega)
    subst hjj
    rw [Fin.lt_iff_val_lt_val, res_val M lam ν hn0 hM E a i j hi hj,
      res_val M lam ν hn0 hM E b i' j hi' hj']
    have := hcol i i' j (by omega)
    have m1 := hMid (i, j) h1 h2
    have m2 := hMid (i', j) h1' h2'
    omega

end

end S518

namespace S518

variable {d : ℕ}

/-- the weight of a single grid value -/
noncomputable def fw (p : Fin d → ℝ) (v : ℤ) : ℝ :=
  if h : 0 ≤ v ∧ v < d then p ⟨v.toNat, by omega⟩ else 1

/-- the weight of a grid function -/
noncomputable def wt {M : ℕ} (p : Fin d → ℝ) (E : Fin d × col M → ℤ) : ℝ := ∏ g, fw p (E g)

lemma fw_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (v : ℤ) : 0 ≤ fw p v := by
  unfold fw; split_ifs <;> simp [hp]

lemma wt_nonneg {M : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (E : Fin d × col M → ℤ) :
    0 ≤ wt p E := Finset.prod_nonneg (fun g _ => fw_nonneg p hp _)

lemma wt_inf_sup {M : ℕ} (p : Fin d → ℝ) (E1 E2 : Fin d × col M → ℤ) :
    wt p E1 * wt p E2 = wt p (E1 ⊓ E2) * wt p (E1 ⊔ E2) := by
  unfold wt
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Pi.inf_apply, Pi.sup_apply]
  rcases le_total (E1 g) (E2 g) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

lemma monomialG_eq {Λ : Finset Box} (p : Fin d → ℝ) (w : Λ → Fin d) :
    monomialG p w = ∏ b, p (w b) := by
  unfold monomialG countG
  rw [← Finset.prod_fiberwise (Finset.univ : Finset Λ) w (fun b => p (w b))]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2]), Finset.prod_const]

section
variable (M : ℕ) (lam ν : YD d) (hl : Antitone lam) (hn : Antitone ν) (hnl : ∀ i, ν i ≤ lam i)
  (hn0 : ∀ i, 0 ≤ ν i) (hM : ∀ i, lam i ≤ M)

include hnl hn0 hM in
lemma wt_ext (p : Fin d → ℝ) (w : skewCells lam ν → Fin d) :
    wt p (ext M lam ν w) = monomialG p w := by
  rw [monomialG_eq]
  unfold wt
  set mid : Fin d × col M → Prop := fun g => ν g.1 < ((g.2 : ℕ) : ℤ) ∧ ((g.2 : ℕ) : ℤ) ≤ lam g.1
    with hmid
  rw [← Finset.prod_filter_of_ne (p := mid)]
  swap
  · intro g _ hg
    by_contra hc
    apply hg
    have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
    unfold fw
    by_cases h1 : ((g.2 : ℕ) : ℤ) ≤ ν g.1
    · rw [ext_left M lam ν w g h1, dif_neg (by omega)]
    · have h2 : lam g.1 < ((g.2 : ℕ) : ℤ) := by
        by_contra h2; exact hc ⟨by omega, by omega⟩
      rw [ext_right M lam ν hnl w g h2, dif_neg (by omega)]
  apply Finset.prod_bij (fun g hg => (⟨(((g.1 : ℕ) : ℤ), ((g.2 : ℕ) : ℤ)),
      (mem_skewCells lam ν _ _).mpr ⟨g.1, rfl, (Finset.mem_filter.mp hg).2.1,
        (Finset.mem_filter.mp hg).2.2⟩⟩ : skewCells lam ν))
  · intro g hg; exact Finset.mem_univ _
  · intro g1 hg1 g2 hg2 h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Prod.ext
    · apply Fin.ext; exact_mod_cast h1
    · apply Fin.ext; exact_mod_cast h2
  · intro b _
    obtain ⟨i, j, hi, hj, h1, h2⟩ := box_coords M lam ν b hn0 hM
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, ?_⟩
    apply Subtype.ext
    simp only
    rw [hi, hj]
  · intro g hg
    have hm := (Finset.mem_filter.mp hg).2
    rw [ext_mid M lam ν w g hm.1 hm.2]
    unfold fw
    rw [dif_pos ⟨by positivity, by exact_mod_cast (w _).isLt⟩]
    congr 1

/-- the finite set of extended fillings -/
noncomputable def S : Finset (Fin d × col M → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d × col M => Finset.Icc (-(d : ℤ)) (2 * d))).filter (Q M lam ν)

lemma mem_S_of (E : Fin d × col M → ℤ) (hQ : Q M lam ν E) (hnl : ∀ i, ν i ≤ lam i) :
    E ∈ S M lam ν := by
  unfold S
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun g => ?_), hQ⟩
  have := Q_bounds M lam ν hnl E hQ g
  have hi : ((g.1 : ℕ) : ℤ) < d := by exact_mod_cast g.1.isLt
  have hi0 : (0 : ℤ) ≤ ((g.1 : ℕ) : ℤ) := by positivity
  rw [Finset.mem_Icc]; constructor <;> omega

include hl hn hnl hn0 hM in
lemma sum_S (p : Fin d → ℝ) : ∑ E ∈ S M lam ν, wt p E = skewSchur lam ν p := by
  unfold skewSchur genSchur genSchurF
  have htriv : ∀ w : skewCells lam ν → Fin d, SatisfiesConstraint (trivialConstraint d _) w := by
    intro w b
    unfold trivialConstraint
    have := (w b).isLt
    constructor <;> simp <;> omega
  simp only [htriv, and_true, one_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (res M lam ν) (ext M lam ν)
  · intro E hE
    have hQ := (Finset.mem_filter.mp hE).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, res_gwt M lam ν hnl hn0 hM E hQ⟩
  · intro w hw
    exact mem_S_of M lam ν _ (ext_Q M lam ν hl hn hnl w (Finset.mem_filter.mp hw).2) hnl
  · intro E hE
    exact ext_res M lam ν hnl hn0 hM E (Finset.mem_filter.mp hE).2
  · intro w hw
    exact res_ext M lam ν hn0 hM w
  · intro E hE
    rw [← wt_ext M lam ν hnl hn0 hM p (res M lam ν E), ext_res M lam ν hnl hn0 hM E (Finset.mem_filter.mp hE).2]

end

end S518

open scoped FinsetFamily in
open S518 in
theorem solution {d : ℕ} (l1 l2 n1 n2 : YD d) (hl1 : IsYD l1) (hl2 : IsYD l2)
    (hn1 : IsYD n1) (hn2 : IsYD n2) (hl1' : ∀ i, 0 ≤ l1 i) (hl2' : ∀ i, 0 ≤ l2 i)
    (hn1' : ∀ i, 0 ≤ n1 i) (hn2' : ∀ i, 0 ≤ n2 i)
    (h1 : ∀ i, n1 i ≤ l1 i) (h2 : ∀ i, n2 i ≤ l2 i) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    skewSchur (fun i => max (l1 i) (l2 i)) (fun i => max (n1 i) (n2 i)) p *
        skewSchur (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)) p ≥
      skewSchur l1 n1 p * skewSchur l2 n2 p := by
  set M : ℕ := Finset.univ.sup (fun i => (max (l1 i) (l2 i)).toNat) with hMdef
  have hMax : ∀ i, max (l1 i) (l2 i) ≤ M := by
    intro i
    have h := Finset.le_sup (f := fun i => (max (l1 i) (l2 i)).toNat) (Finset.mem_univ i)
    have h' : ((max (l1 i) (l2 i)).toNat : ℤ) ≤ (M : ℤ) := by exact_mod_cast h
    have := Int.self_le_toNat (max (l1 i) (l2 i))
    omega
  have hM1 : ∀ i, l1 i ≤ M := fun i => le_trans (le_max_left _ _) (hMax i)
  have hM2 : ∀ i, l2 i ≤ M := fun i => le_trans (le_max_right _ _) (hMax i)
  have hMm : ∀ i, min (l1 i) (l2 i) ≤ M := fun i => le_trans (min_le_left _ _) (hM1 i)
  -- the four shapes
  have aL : Antitone (fun i => max (l1 i) (l2 i)) := fun i j hij => max_le_max (hl1 hij) (hl2 hij)
  have aN : Antitone (fun i => max (n1 i) (n2 i)) := fun i j hij => max_le_max (hn1 hij) (hn2 hij)
  have aLm : Antitone (fun i => min (l1 i) (l2 i)) := fun i j hij => min_le_min (hl1 hij) (hl2 hij)
  have aNm : Antitone (fun i => min (n1 i) (n2 i)) := fun i j hij => min_le_min (hn1 hij) (hn2 hij)
  have nlM : ∀ i, max (n1 i) (n2 i) ≤ max (l1 i) (l2 i) := fun i => max_le_max (h1 i) (h2 i)
  have nlm : ∀ i, min (n1 i) (n2 i) ≤ min (l1 i) (l2 i) := fun i => min_le_min (h1 i) (h2 i)
  have n0M : ∀ i, 0 ≤ max (n1 i) (n2 i) := fun i => le_trans (hn1' i) (le_max_left _ _)
  have n0m : ∀ i, 0 ≤ min (n1 i) (n2 i) := fun i => le_min (hn1' i) (hn2' i)
  rw [← sum_S M l1 n1 hl1 hn1 h1 hn1' hM1 p, ← sum_S M l2 n2 hl2 hn2 h2 hn2' hM2 p,
    ← sum_S M _ _ aL aN nlM n0M hMax p, ← sum_S M _ _ aLm aNm nlm n0m hMm p]
  have hff := four_functions_theorem (wt (M := M) p) (wt p) (wt p) (wt p)
    (fun E => wt_nonneg p hp E) (fun E => wt_nonneg p hp E) (fun E => wt_nonneg p hp E)
    (fun E => wt_nonneg p hp E) (fun a b => le_of_eq (wt_inf_sup p a b)) (S M l1 n1) (S M l2 n2)
  have hsub1 : S M l1 n1 ⊼ S M l2 n2 ⊆ S M (fun i => max (l1 i) (l2 i)) (fun i => max (n1 i) (n2 i)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_infs.mp hx
    exact mem_S_of M _ _ _ (Q_inf M l1 l2 n1 n2 h1 h2 a b (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2) nlM
  have hsub2 : S M l1 n1 ⊻ S M l2 n2 ⊆ S M (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sups.mp hx
    exact mem_S_of M _ _ _ (Q_sup M l1 l2 n1 n2 h1 h2 a b (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2) nlm
  have e1 := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun E _ _ => wt_nonneg p hp E)
  have e2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun E _ _ => wt_nonneg p hp E)
  have p1 : 0 ≤ ∑ E ∈ S M l1 n1 ⊼ S M l2 n2, wt p E :=
    Finset.sum_nonneg (fun E _ => wt_nonneg p hp E)
  have p2 : 0 ≤ ∑ E ∈ S M (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)), wt p E :=
    Finset.sum_nonneg (fun E _ => wt_nonneg p hp E)
  calc (∑ E ∈ S M l1 n1, wt p E) * (∑ E ∈ S M l2 n2, wt p E)
      ≤ (∑ E ∈ S M l1 n1 ⊼ S M l2 n2, wt p E) * (∑ E ∈ S M l1 n1 ⊻ S M l2 n2, wt p E) := hff
    _ ≤ (∑ E ∈ S M l1 n1 ⊼ S M l2 n2, wt p E) *
        (∑ E ∈ S M (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)), wt p E) :=
        mul_le_mul_of_nonneg_left e2 p1
    _ ≤ _ := mul_le_mul_of_nonneg_right e1 p2
