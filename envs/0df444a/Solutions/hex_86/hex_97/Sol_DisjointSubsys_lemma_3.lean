-- Prove2me | solution 1 for DisjointSubsys.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:40:19.760178+00:00
-- url     : https://prove2.me/submissions/32c4cb71-a9cb-44de-ad1f-59454902582f

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams
import Theorems.hex_97.hex_7a.Thm_DisjointSubsys_lemma_2

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace L3Aux

open DisjointSubsys Finset

variable {m : ℕ}

/-- The chord around the `A`-arc `2e`. -/
def ch (e : Fin m) : Fin (2 * m) × Fin (2 * m) :=
  (⟨2 * e.val, by omega⟩, ⟨2 * e.val + 1, by omega⟩)

lemma ch_inj : Function.Injective (ch (m := m)) := by
  intro e e' h
  have := congrArg (fun c => c.1.val) h
  simp [ch] at this
  exact Fin.ext this

open Classical in
def chords (E : Finset (Fin m)) : Finset (Fin (2 * m) × Fin (2 * m)) := E.image ch

open Classical in
def faceOf (E : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  univ.filter (fun a => ∀ e ∈ E, a.val ≠ 2 * e.val)

def dg (E : Finset (Fin m)) : DiagramData m := (chords E, faceOf E)

lemma inside_ch (e : Fin m) (a : Fin (2 * m)) : chordInside (ch e) a ↔ a.val = 2 * e.val := by
  unfold chordInside ch
  simp only [Fin.le_def, Fin.lt_def]
  omega

lemma mem_chords {E : Finset (Fin m)} {c : Fin (2 * m) × Fin (2 * m)} :
    c ∈ chords E ↔ ∃ e ∈ E, ch e = c := by
  classical
  unfold chords
  simp

lemma mem_faceOf {E : Finset (Fin m)} {a : Fin (2 * m)} :
    a ∈ faceOf E ↔ ∀ e ∈ E, a.val ≠ 2 * e.val := by
  classical
  unfold faceOf
  simp

lemma away_ch {E : Finset (Fin m)} {e : Fin m} (he : e ∈ E) :
    awayArcs (ch e) (faceOf E) = {(ch e).1} := by
  classical
  have hno : ¬ ∃ j ∈ faceOf E, chordInside (ch e) j := by
    rintro ⟨j, hj, hjin⟩
    rw [inside_ch] at hjin
    exact (mem_faceOf.mp hj) e he hjin
  ext a
  unfold awayArcs
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [iff_true_intro hno, iff_true, inside_ch]
  constructor
  · intro h; exact Fin.ext (by simp [ch, h])
  · intro h; rw [h]; simp [ch]

lemma card_chords' (E : Finset (Fin m)) : (chords E).card = E.card := by
  classical
  unfold chords
  exact card_image_of_injective _ ch_inj

lemma dg_valid (E : Finset (Fin m)) (k : ℕ) (hm : 1 ≤ m) (hE : E.card + k = m) :
    IsAnnulusDiagram m (2 * k) (dg E) := by
  classical
  refine
    { chord_lt := ?_
      chord_disjoint := ?_
      noncrossing := ?_
      card_chords := ?_
      face_nonempty := ?_
      face_class := ?_
      cut_on_face := ?_ }
  · intro c hc
    obtain ⟨e, _, rfl⟩ := mem_chords.mp hc
    simp [ch, Fin.lt_def]
  · intro c hc c' hc' hne
    obtain ⟨e, _, rfl⟩ := mem_chords.mp hc
    obtain ⟨e', _, rfl⟩ := mem_chords.mp hc'
    have hee : e.val ≠ e'.val := fun h => hne (by rw [Fin.ext h])
    simp only [ch, ne_eq, Fin.mk.injEq]
    omega
  · intro c hc c' hc'
    obtain ⟨e, _, rfl⟩ := mem_chords.mp hc
    obtain ⟨e', _, rfl⟩ := mem_chords.mp hc'
    simp only [ch, Fin.lt_def]
    omega
  · show 2 * (chords E).card + 2 * k = 2 * m
    rw [card_chords']; omega
  · refine ⟨⟨1, by omega⟩, mem_faceOf.mpr ?_⟩
    intro e _
    simp
    omega
  · intro j hj a
    have hj' := mem_faceOf.mp hj
    constructor
    · intro ha c hc
      obtain ⟨e, he, rfl⟩ := mem_chords.mp hc
      rw [inside_ch, inside_ch]
      exact ⟨fun h => absurd h (hj' e he), fun h => absurd h ((mem_faceOf.mp ha) e he)⟩
    · intro h
      apply mem_faceOf.mpr
      intro e he hae
      have := (h (ch e) (mem_chords.mpr ⟨e, he, rfl⟩)).mpr ((inside_ch e a).mpr hae)
      exact hj' e he ((inside_ch e j).mp this)
  · intro a ha
    apply mem_faceOf.mpr
    intro e he hae
    have := (ha (ch e) (mem_chords.mpr ⟨e, he, rfl⟩)).1
    apply this
    exact Fin.ext (by simp [ch, hae])

lemma dg_simple (E : Finset (Fin m)) :
    ∀ c ∈ (dg E).1, ∃ k : Fin (2 * m), k.val % 2 = 0 ∧ awayArcs c (dg E).2 = {k} := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := mem_chords.mp hc
  refine ⟨(ch e).1, by simp [ch], away_ch he⟩

lemma away_eq (c : Fin (2 * m) × Fin (2 * m)) (F : Finset (Fin (2 * m))) (a : Fin (2 * m)) :
    a ∈ awayArcs c F ↔ (chordInside c a ↔ ¬ ∃ j ∈ F, chordInside c j) := by
  classical
  unfold awayArcs
  simp

/-- An away set consisting of `A`-arcs only is the single arc enclosed by an elementary chord. -/
lemma even_only (c : Fin (2 * m) × Fin (2 * m)) (hc : c.1 < c.2) (F : Finset (Fin (2 * m)))
    (hne : (awayArcs c F).Nonempty) (hev : ∀ a ∈ awayArcs c F, a.val % 2 = 0) :
    c.2.val = c.1.val + 1 ∧ c.1.val % 2 = 0 ∧ ¬ ∃ j ∈ F, chordInside c j := by
  have hm : 0 < 2 * m := by have := c.1.isLt; omega
  by_cases hin : ∃ j ∈ F, chordInside c j
  · exfalso
    have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ awayArcs c F := by
      rw [away_eq]
      simp only [hin, not_true_eq_false, iff_false]
      unfold chordInside
      simp only [Fin.le_def, Fin.lt_def, not_and, not_lt]
      intro _
      have := c.2.isLt
      omega
    have := hev _ hlast
    simp at this
    omega
  · have h1 : c.1 ∈ awayArcs c F := by
      rw [away_eq]
      simp only [hin, not_false_eq_true, iff_true]
      exact ⟨le_rfl, hc⟩
    refine ⟨?_, hev _ h1, hin⟩
    by_contra hne2
    have hlt : c.1.val + 1 < c.2.val := by
      have := Fin.lt_def.mp hc; omega
    have h2 : (⟨c.1.val + 1, by omega⟩ : Fin (2 * m)) ∈ awayArcs c F := by
      rw [away_eq]
      simp only [hin, not_false_eq_true, iff_true]
      unfold chordInside
      simp only [Fin.le_def, Fin.lt_def]
      omega
    have e1 := hev _ h1
    have e2 := hev _ h2
    simp at e2
    omega

lemma away_nonempty (c : Fin (2 * m) × Fin (2 * m)) (hc : c.1 < c.2) (F : Finset (Fin (2 * m))) :
    (awayArcs c F).Nonempty := by
  have hm : 0 < 2 * m := by have := c.1.isLt; omega
  by_cases hin : ∃ j ∈ F, chordInside c j
  · refine ⟨⟨2 * m - 1, by omega⟩, ?_⟩
    rw [away_eq]
    simp only [hin, not_true_eq_false, iff_false]
    unfold chordInside
    simp only [Fin.le_def, Fin.lt_def, not_and, not_lt]
    intro _
    have := c.2.isLt
    omega
  · refine ⟨c.1, ?_⟩
    rw [away_eq]
    simp only [hin, not_false_eq_true, iff_true]
    exact ⟨le_rfl, hc⟩

lemma simple_eq (k : ℕ) (d : DiagramData m) (hd : IsAnnulusDiagram m (2 * k) d)
    (hs : ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'}) :
    ∃ E : Finset (Fin m), E.card + k = m ∧ d = dg E := by
  classical
  have key : ∀ c ∈ d.1, c.2.val = c.1.val + 1 ∧ c.1.val % 2 = 0 ∧ ¬ ∃ j ∈ d.2, chordInside c j := by
    intro c hc
    obtain ⟨k', hk', hk'eq⟩ := hs c hc
    apply even_only c (hd.chord_lt c hc) d.2 (away_nonempty c (hd.chord_lt c hc) d.2)
    intro a ha
    rw [hk'eq, mem_singleton] at ha
    rw [ha]; exact hk'
  set E : Finset (Fin m) := univ.filter (fun e => ch e ∈ d.1) with hEdef
  have hch : ∀ c ∈ d.1, ∃ e : Fin m, ch e = c := by
    intro c hc
    obtain ⟨h2, h1, _⟩ := key c hc
    refine ⟨⟨c.1.val / 2, by have := c.1.isLt; omega⟩, ?_⟩
    apply Prod.ext
    · apply Fin.ext; simp [ch]; omega
    · apply Fin.ext; simp [ch]; omega
  have hchords : d.1 = chords E := by
    ext c
    rw [mem_chords]
    constructor
    · intro hc
      obtain ⟨e, rfl⟩ := hch c hc
      exact ⟨e, by simp [hEdef, hc], rfl⟩
    · rintro ⟨e, he, rfl⟩
      simpa [hEdef] using he
  have hface : d.2 = faceOf E := by
    obtain ⟨j0, hj0⟩ := hd.face_nonempty
    have hj0in : ∀ c ∈ d.1, ¬ chordInside c j0 := by
      intro c hc hin
      exact (key c hc).2.2 ⟨j0, hj0, hin⟩
    ext a
    rw [hd.face_class j0 hj0 a, mem_faceOf]
    constructor
    · intro h e he hae
      have hce : ch e ∈ d.1 := by simpa [hEdef] using he
      exact hj0in _ hce ((h _ hce).mpr ((inside_ch e a).mpr hae))
    · intro h c hc
      obtain ⟨e, rfl⟩ := hch c hc
      have he : e ∈ E := by simp [hEdef, hc]
      rw [inside_ch, inside_ch]
      exact ⟨fun h' => absurd h' (fun h'' => hj0in _ hc ((inside_ch e j0).mpr h'')),
        fun h' => absurd h' (h e he)⟩
  refine ⟨E, ?_, ?_⟩
  · have hc := hd.card_chords
    rw [hchords, card_chords'] at hc
    omega
  · rw [show d = (d.1, d.2) from rfl, hchords, hface]; rfl

/-- The equal interval lengths, as in `thetaEq`. -/
def eqL (m na nb : ℕ) : Fin (2 * m) → ℕ := fun k => if k.val % 2 = 0 then na else nb

lemma weight_dg (q na nb : ℕ) (E : Finset (Fin m)) :
    diagramWeight q (eqL m na nb) (dg E) = (((q : ℝ) ^ na)⁻¹) ^ E.card := by
  classical
  unfold diagramWeight
  show ∏ c ∈ chords E, ((q : ℝ) ^ (∑ k ∈ awayArcs c (faceOf E), eqL m na nb k))⁻¹ = _
  unfold chords
  rw [prod_image (fun e _ e' _ h => ch_inj h)]
  rw [prod_congr rfl (fun e he => by rw [away_ch he, sum_singleton])]
  have : ∀ e : Fin m, eqL m na nb (ch e).1 = na := by
    intro e; simp [eqL, ch]
  simp only [this, prod_const]

open Classical in
lemma filter_eq (k : ℕ) (hk : k ≤ m) (hm : 1 ≤ m) :
    (annulusDiagrams m (2 * k)).filter
        (fun d => ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'}) =
      (powersetCard (m - k) (univ : Finset (Fin m))).image dg := by
  ext d
  simp only [mem_filter, mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hd, hs⟩
    have hd' : IsAnnulusDiagram m (2 * k) d := by
      unfold annulusDiagrams at hd; simpa using hd
    obtain ⟨E, hE, rfl⟩ := simple_eq k d hd' hs
    exact ⟨E, by omega, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    refine ⟨?_, dg_simple E⟩
    unfold annulusDiagrams
    simp only [mem_filter, mem_univ, true_and]
    exact dg_valid E k hm (by omega)

lemma dg_injective : Function.Injective (dg (m := m)) := by
  intro E E' h
  have h1 : chords E = chords E' := congrArg Prod.fst h
  unfold chords at h1
  exact image_injective ch_inj h1

theorem thetaEq_eq (q m na nb k : ℕ) (hk : k ≤ m) (hm : 1 ≤ m) :
    thetaEq q m na nb (2 * k) = (m.choose k : ℝ) * (((q : ℝ) ^ na)⁻¹) ^ (m - k) := by
  unfold thetaEq
  rw [filter_eq k hk hm, sum_image (fun E _ E' _ h => dg_injective h)]
  have : ∀ E ∈ powersetCard (m - k) (univ : Finset (Fin m)),
      diagramWeight q (fun k : Fin (2 * m) => if k.val % 2 = 0 then na else nb) (dg E) =
        (((q : ℝ) ^ na)⁻¹) ^ (m - k) := by
    intro E hE
    rw [mem_powersetCard] at hE
    have := weight_dg (m := m) q na nb E
    unfold eqL at this
    rw [this, hE.2]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.choose_symm hk, nsmul_eq_mul]

/-! ### The remainder: non-elementary diagrams are suppressed -/

lemma nonsimple_odd (c : Fin (2 * m) × Fin (2 * m)) (hc : c.1 < c.2) (F : Finset (Fin (2 * m)))
    (hns : ¬ ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c F = {k'}) :
    ∃ a ∈ awayArcs c F, a.val % 2 = 1 := by
  by_contra hall
  push Not at hall
  have hev : ∀ a ∈ awayArcs c F, a.val % 2 = 0 := by
    intro a ha; have := hall a ha; omega
  obtain ⟨h2, h1, hno⟩ := even_only c hc F (away_nonempty c hc F) hev
  apply hns
  refine ⟨c.1, h1, ?_⟩
  ext a
  rw [away_eq, mem_singleton]
  simp only [hno, not_false_eq_true, iff_true]
  unfold chordInside
  constructor
  · rintro ⟨ha1, ha2⟩
    apply Fin.ext
    have := Fin.le_def.mp ha1
    have := Fin.lt_def.mp ha2
    omega
  · rintro rfl
    exact ⟨le_rfl, hc⟩

lemma weight_le (q m na nb k : ℕ) (hq : 2 ≤ q) (hk : k ≤ m) (hcase : na ≤ nb ∨ m = 1)
    (d : DiagramData m) (hd : IsAnnulusDiagram m (2 * k) d)
    (hns : ¬ ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'}) :
    diagramWeight q (eqL m na nb) d ≤
      ((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb) := by
  classical
  push Not at hns
  obtain ⟨c0, hc0, hns0⟩ := hns
  set s : Fin (2 * m) × Fin (2 * m) → ℕ := fun c => ∑ a ∈ awayArcs c d.2, eqL m na nb a with hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqpos : (0 : ℝ) < q := by linarith
  -- the weight is `q^{-S}`
  have hw : diagramWeight q (eqL m na nb) d = ((q : ℝ) ^ (∑ c ∈ d.1, s c))⁻¹ := by
    unfold diagramWeight
    rw [prod_inv_distrib, prod_pow_eq_pow_sum]
  -- lower bound for `S`
  have hs0 : nb ≤ s c0 := by
    obtain ⟨a, ha, hodd⟩ := nonsimple_odd c0 (hd.chord_lt c0 hc0) d.2 (by
      rintro ⟨k', hk'1, hk'2⟩; exact hns0 k' hk'1 hk'2)
    have : eqL m na nb a = nb := by simp [eqL]; omega
    rw [← this]
    exact single_le_sum (f := fun a => eqL m na nb a) (fun _ _ => Nat.zero_le _) ha
  have hcard := hd.card_chords
  have hrest : (d.1.card - 1) * na ≤ ∑ c ∈ d.1.erase c0, s c := by
    rcases hcase with hle | hm1
    · have hcard' : (d.1.erase c0).card = d.1.card - 1 := card_erase_of_mem hc0
      rw [← hcard', ← smul_eq_mul]
      apply card_nsmul_le_sum
      intro c hc
      have hc' := mem_of_mem_erase hc
      obtain ⟨a, ha⟩ := away_nonempty c (hd.chord_lt c hc') d.2
      have : na ≤ eqL m na nb a := by unfold eqL; split_ifs <;> omega
      exact this.trans (single_le_sum (f := fun a => eqL m na nb a) (fun _ _ => Nat.zero_le _) ha)
    · subst hm1
      have : d.1.card ≤ 1 := by omega
      have : d.1.card - 1 = 0 := by omega
      rw [this, zero_mul]
      exact Nat.zero_le _
  have hS : m * na + nb ≤ (∑ c ∈ d.1, s c) + k * na + na := by
    rw [← add_sum_erase _ _ hc0]
    have h1 : 1 ≤ d.1.card := card_pos.mpr ⟨c0, hc0⟩
    have h2 : d.1.card = m - k := by omega
    have : m * na = (d.1.card - 1) * na + k * na + na := by
      rw [h2]
      have hmk : 1 ≤ m - k := by omega
      calc m * na = (m - k - 1 + k + 1) * na := by congr 1; omega
        _ = _ := by ring
    omega
  rw [hw]
  have hpow : (q : ℝ) ^ (m * na + nb) ≤ (q : ℝ) ^ ((∑ c ∈ d.1, s c) + k * na + na) :=
    pow_le_pow_right₀ hq1 hS
  have e1 : ((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb) =
      (q : ℝ) ^ (k * na + na) / (q : ℝ) ^ (m * na + nb) := by
    rw [← pow_mul, pow_add, pow_add, mul_comm na k]
    field_simp
  rw [e1, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← pow_add]
  calc (q : ℝ) ^ (m * na + nb) ≤ (q : ℝ) ^ ((∑ c ∈ d.1, s c) + k * na + na) := hpow
    _ = (q : ℝ) ^ (k * na + na + ∑ c ∈ d.1, s c) := by ring_nf

theorem vartheta_le (q m na nb k : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) (hk : k ≤ m)
    (hcase : na ≤ nb ∨ m = 1) :
    vartheta q m (equalLengths m na nb) (2 * k) ≤ thetaEq q m na nb (2 * k) +
      ((annulusDiagrams m (2 * k)).card : ℝ) *
        (((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb)) := by
  classical
  unfold vartheta thetaEq
  rw [← sum_filter_add_sum_filter_not (annulusDiagrams m (2 * k))
    (fun d => ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'})]
  apply add_le_add (le_of_eq rfl)
  calc ∑ d ∈ (annulusDiagrams m (2 * k)).filter
          (fun d => ¬ ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'}),
        diagramWeight q (equalLengths m na nb) d
      ≤ ∑ d ∈ (annulusDiagrams m (2 * k)).filter
          (fun d => ¬ ∀ c ∈ d.1, ∃ k' : Fin (2 * m), k'.val % 2 = 0 ∧ awayArcs c d.2 = {k'}),
          (((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb)) := by
        apply sum_le_sum
        intro d hd
        rw [mem_filter] at hd
        have hd' : IsAnnulusDiagram m (2 * k) d := by
          have := hd.1; unfold annulusDiagrams at this; simpa using this
        exact weight_le q m na nb k hq hk hcase d hd' hd.2
    _ ≤ ((annulusDiagrams m (2 * k)).card : ℝ) *
          (((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb)) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_filter_le _ _

lemma sum_eqL (m na nb : ℕ) : ∑ k : Fin (2 * m), equalLengths m na nb k = m * (na + nb) := by
  unfold equalLengths
  rw [Fin.sum_univ_eq_sum_range (fun i => if i % 2 = 0 then na else nb)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    simp only [h1, h2, if_true, one_ne_zero, if_false]
    ring

end L3Aux

open L3Aux DisjointSubsys MeasureTheory Finset in
theorem solution : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q na nb : ℕ), 2 ≤ q → 1 ≤ na → 1 ≤ nb → (na ≤ nb ∨ m = 1) → Even (m * (na + nb)) →
    ∀ (r : Fin (m * (na + nb))) (φ : Config q (m * (na + nb)) → ℂ), IsUnitVec φ →
    ∀ t : ℕ, 1 ≤ t →
      (∫ g, purity (rhoA (equalSubsystem m na nb r) (brickwork g) φ) ∂gateLaw q (m * (na + nb)) t ≤
        ∑ k ∈ Finset.range (m + 1),
          (thetaEq q m na nb (2 * k) * alpha q t ^ (2 * k) +
            C * (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) / (q : ℝ) ^ (m * na) *
              ((q : ℝ) ^ na / (q : ℝ) ^ nb))) ∧
      ∀ k ∈ Finset.range (m + 1),
        thetaEq q m na nb (2 * k) * alpha q t ^ (2 * k) =
          (Nat.choose m k : ℝ) / (q : ℝ) ^ (m * na) *
            (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) := by
  intro m hm
  refine ⟨∑ k ∈ range (m + 1), ((annulusDiagrams m (2 * k)).card : ℝ), by positivity, ?_⟩
  intro q na nb hq hna hnb hcase heven r φ hφ t ht
  have hα : 0 ≤ alpha q t := by unfold alpha; positivity
  have hsq : ∀ k : ℕ, (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) =
      ((q : ℝ) ^ na) ^ k * alpha q t ^ (2 * k) := by
    intro k
    rw [mul_pow, pow_mul, Real.sq_sqrt (by positivity)]
  constructor
  · have hℓ : ∀ k, 1 ≤ equalLengths m na nb k := by
      intro k; unfold equalLengths; split_ifs <;> omega
    have h2 := lemma_2 q (m * (na + nb)) m t hq heven hm (equalLengths m na nb) hℓ (sum_eqL m na nb)
      r ht φ hφ
    refine h2.trans (sum_le_sum fun k hk => ?_)
    have hk' : k ≤ m := by have := mem_range.mp hk; omega
    have hv := vartheta_le q m na nb k hq hm hk' hcase
    have hcardle : ((annulusDiagrams m (2 * k)).card : ℝ) ≤
        ∑ k ∈ range (m + 1), ((annulusDiagrams m (2 * k)).card : ℝ) :=
      single_le_sum (f := fun k => ((annulusDiagrams m (2 * k)).card : ℝ)) (fun _ _ => by positivity) hk
    have hB : 0 ≤ ((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb) := by
      positivity
    rw [hsq k]
    have hα2 : 0 ≤ alpha q t ^ (2 * k) := by positivity
    calc vartheta q m (equalLengths m na nb) (2 * k) * alpha q t ^ (2 * k)
        ≤ (thetaEq q m na nb (2 * k) + ((annulusDiagrams m (2 * k)).card : ℝ) *
            (((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb))) *
            alpha q t ^ (2 * k) := mul_le_mul_of_nonneg_right hv hα2
      _ ≤ (thetaEq q m na nb (2 * k) + (∑ k ∈ range (m + 1), ((annulusDiagrams m (2 * k)).card : ℝ)) *
            (((q : ℝ) ^ na) ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb))) *
            alpha q t ^ (2 * k) := by
          apply mul_le_mul_of_nonneg_right _ hα2
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcardle hB)
      _ = _ := by ring
  · intro k hk
    have hk' : k ≤ m := by have := mem_range.mp hk; omega
    rw [thetaEq_eq q m na nb k hk' hm, hsq k]
    have hq0 : (0 : ℝ) < (q : ℝ) ^ na := by positivity
    have hpow : (q : ℝ) ^ (m * na) = ((q : ℝ) ^ na) ^ (m - k) * ((q : ℝ) ^ na) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk', ← pow_mul, mul_comm]
    rw [hpow, inv_pow]
    field_simp
