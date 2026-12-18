-- Prove2me | solution 1 for TTIDecodePTAS.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:53:10.181189+00:00
-- url     : https://prove2.me/submissions/b7d9f77f-591f-4e9f-a9dc-2a2f995076d1

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

open TTIDecodePTAS Finset
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L11

variable {C : TTICode} {L : ℕ} [NeZero L]

lemma zmod2_aux (x y : ZMod 2) : x + (y + x) = y := by
  revert x y; decide

lemma zmod2_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma symp_add_right (u v w : Err L C.q) : symp u (v + w) = symp u v + symp u w := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

lemma syndrome_add (e₁ e₂ : Err L C.q) :
    syndrome C (e₁ + e₂) = syndrome C e₁ + syndrome C e₂ := by
  funext g
  simp only [syndrome, Pi.add_apply]
  exact symp_add_right _ _ _

lemma syndrome_zero : syndrome C (0 : Err L C.q) = 0 := by
  funext g
  simp [syndrome, symp]

lemma gen_eq_zero_of_not_mem (k : Fin C.nGen) (p : Site L) (i : Qubit L C.q)
    (h : i.1 ∉ plaquetteCorners p) : gen C L (k, p) i = 0 := by
  unfold gen
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg]
  intro heq
  apply h
  unfold plaquetteCorners
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq.symm⟩

lemma syndrome_eq_of_agree (e₁ e₂ : Err L C.q) (k : Fin C.nGen) (p : Site L)
    (h : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p → e₁ i = e₂ i) :
    syndrome C e₁ (k, p) = syndrome C e₂ (k, p) := by
  unfold syndrome symp
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1 ∈ plaquetteCorners p
  · rw [h i hi]
  · rw [gen_eq_zero_of_not_mem k p i hi]; simp

/-- Iterated transport along a path of plaquettes `P k, …, P N`. -/
lemma iter_transport (hS : HasStringOperators C) (P : ℕ → Site L) (N : ℕ)
    (hadj : ∀ n < N, DualAdj (P n) (P (n+1))) :
    ∀ j k, k + j = N → ∀ f : Err L C.q,
      (∀ g : Gen C L, syndrome C f g ≠ 0 → ∃ n, k ≤ n ∧ n ≤ N ∧ g.2 = P n) →
      ∃ o : Err L C.q, (∀ i, o i ≠ 0 → ∃ n, k ≤ n ∧ n ≤ N ∧ i.1 ∈ plaquetteCorners (P n)) ∧
        syndrome C o = syndrome C f := by
  intro j
  induction j with
  | zero =>
    intro k hk f hf
    simp only [add_zero] at hk
    subst hk
    obtain ⟨o, ho1, ho2⟩ := hS.local_neutral L f (P k) (by
      intro g hg
      obtain ⟨n, h1, h2, h3⟩ := hf g hg
      have : n = k := le_antisymm h2 h1
      subst this; exact h3)
    refine ⟨o, ?_, ho2⟩
    intro i hi
    exact ⟨k, le_refl _, le_refl _, ho1 i hi⟩
  | succ j ih =>
    intro k hk f hf
    have hkN : k < N := by omega
    obtain ⟨o₁, ho₁s, ho₁g, ho₁p⟩ := hS.transport L f (P k) (P (k+1)) (hadj k hkN)
    obtain ⟨o', ho's, ho'g⟩ := ih (k+1) (by omega) (f + o₁) (by
      intro g hg
      rw [syndrome_add] at hg
      simp only [Pi.add_apply] at hg
      by_cases h1 : g.2 = P k
      · exfalso; apply hg
        obtain ⟨kk, pp⟩ := g
        simp only at h1; subst h1
        rw [ho₁p kk]; exact zmod2_self _
      · by_cases h2 : g.2 = P (k+1)
        · exact ⟨k+1, le_refl _, by omega, h2⟩
        · have h3 : syndrome C o₁ g = 0 := by
            by_contra hne
            rcases ho₁g g hne with h | h
            · exact h1 h
            · exact h2 h
          rw [h3, add_zero] at hg
          obtain ⟨n, hn1, hn2, hn3⟩ := hf g hg
          have : n ≠ k := by rintro rfl; exact h1 hn3
          exact ⟨n, by omega, hn2, hn3⟩)
    refine ⟨o₁ + o', ?_, ?_⟩
    · intro i hi
      simp only [Pi.add_apply] at hi
      by_cases h : o₁ i = 0
      · rw [h, zero_add] at hi
        obtain ⟨n, hn1, hn2, hn3⟩ := ho's i hi
        exact ⟨n, by omega, hn2, hn3⟩
      · have := ho₁s i h
        rw [Finset.mem_union] at this
        rcases this with h' | h'
        · exact ⟨k, le_refl _, by omega, h'⟩
        · exact ⟨k+1, by omega, by omega, h'⟩
    · rw [syndrome_add, ho'g, syndrome_add]
      funext g; simp only [Pi.add_apply]
      exact zmod2_aux _ _


/-! ### Integer coordinates -/

/-- The site at integer offset `(X, Y)` from the base point `o`. -/
def Φ (o : Site L) (X Y : ℤ) : Site L := (o.1 + (X : ZMod L), o.2 + (Y : ZMod L))

/-- The site at position `t` along and offset `δ` across a segment based at `o + (A, B)`. -/
def pt (o : Site L) (vert : Bool) (A B t δ : ℤ) : Site L :=
  if vert then Φ o (A + δ) (B + t) else Φ o (A + t) (B + δ)

omit [NeZero L] in
lemma Φ_eq_iff (o : Site L) (X Y X' Y' : ℤ) :
    Φ o X Y = Φ o X' Y' ↔ (L:ℤ) ∣ X' - X ∧ (L:ℤ) ∣ Y' - Y := by
  unfold Φ
  rw [Prod.mk.injEq, add_right_inj, add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]

omit [NeZero L] in
lemma pt_eq_iff (o : Site L) (vert : Bool) (A B t δ t' δ' : ℤ) :
    pt o vert A B t δ = pt o vert A B t' δ' ↔ (L:ℤ) ∣ t' - t ∧ (L:ℤ) ∣ δ' - δ := by
  unfold pt
  have e1 : (A + t') - (A + t) = t' - t := by ring
  have e2 : (B + δ') - (B + δ) = δ' - δ := by ring
  have e3 : (A + δ') - (A + δ) = δ' - δ := by ring
  have e4 : (B + t') - (B + t) = t' - t := by ring
  cases vert
  · simp only [Bool.false_eq_true, if_false, Φ_eq_iff, e1, e2]
  · simp only [if_true, Φ_eq_iff, e3, e4]; exact and_comm

lemma eq_of_dvd_of_bound {L : ℕ} {x y : ℤ} (h : (L:ℤ) ∣ y - x) (h1 : y - x < L) (h2 : x - y < L) :
    x = y := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
  linarith

omit [NeZero L] in
lemma corner_pt (o : Site L) (vert : Bool) (A B t δ : ℤ) (dx dy : Fin 2) :
    corner (pt o vert A B t δ) dx dy =
      pt o vert A B (t + if vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ))
        (δ + if vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ)) := by
  unfold corner pt Φ
  cases vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]
    constructor <;> push_cast <;> ring

omit [NeZero L] in
lemma corner_inj (p p' : Site L) (dx dy : Fin 2) (h : corner p dx dy = corner p' dx dy) :
    p = p' := by
  unfold corner at h
  rw [Prod.mk.injEq, add_left_inj, add_left_inj] at h
  exact Prod.ext h.1 h.2

omit [NeZero L] in
lemma dualAdj_pt (o : Site L) (vert : Bool) (A B t δ t' δ' : ℤ)
    (h : (t' = t + 1 ∧ δ' = δ) ∨ (t' = t - 1 ∧ δ' = δ) ∨ (t' = t ∧ δ' = δ + 1) ∨
      (t' = t ∧ δ' = δ - 1)) :
    DualAdj (pt o vert A B t δ) (pt o vert A B t' δ') := by
  unfold DualAdj pt Φ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases vert <;>
    simp only [Bool.false_eq_true, if_false, if_true]
  · left; ext <;> simp only <;> push_cast <;> ring
  · right; right; left; ext <;> simp only <;> push_cast <;> ring
  · right; left; ext <;> simp only <;> push_cast <;> ring
  · right; right; right; ext <;> simp only <;> push_cast <;> ring
  · right; right; left; ext <;> simp only <;> push_cast <;> ring
  · left; ext <;> simp only <;> push_cast <;> ring
  · right; right; right; ext <;> simp only <;> push_cast <;> ring
  · right; left; ext <;> simp only <;> push_cast <;> ring

/-! ### Coordinates along a segment -/

section Seg
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

/-- The site at position `t` along `T` and offset `δ` perpendicular to it. -/
def Pt (t δ : ℤ) : Site L :=
  pt (origin s0 D) T.vert ((T.kx * sideLen s0 i0 T.lev : ℕ) : ℤ)
    ((T.ky * sideLen s0 i0 T.lev : ℕ) : ℤ) t δ

omit [NeZero L] in
lemma segPt_eq_Pt (t : ℕ) : segPt (L := L) s0 i0 D T t = Pt s0 i0 D T t 0 := by
  unfold segPt Pt pt Φ
  cases T.vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]
    constructor <;> push_cast <;> ring

omit [NeZero L] in
lemma mem_segVerts (v : Site L) :
    v ∈ segVerts s0 i0 D T ↔ ∃ u : ℤ, 0 ≤ u ∧ u ≤ sideLen s0 i0 T.lev ∧ v = Pt s0 i0 D T u 0 := by
  unfold segVerts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact ⟨u, by omega, by omega, segPt_eq_Pt s0 i0 D T u⟩
  · rintro ⟨u, h0, h1, rfl⟩
    refine ⟨u.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [segPt_eq_Pt]; congr 1; omega

omit [NeZero L] in
lemma mem_segInterior (v : Site L) :
    v ∈ segInterior s0 i0 D T ↔
      ∃ u : ℤ, 1 ≤ u ∧ u ≤ (sideLen s0 i0 T.lev : ℤ) - 1 ∧ v = Pt s0 i0 D T u 0 := by
  unfold segInterior
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Finset.mem_Ioo] at hu
    exact ⟨u, by omega, by omega, segPt_eq_Pt s0 i0 D T u⟩
  · rintro ⟨u, h0, h1, rfl⟩
    refine ⟨u.toNat, ?_, ?_⟩
    · rw [Finset.mem_Ioo]; omega
    · rw [segPt_eq_Pt]; congr 1; omega

omit [NeZero L] in
lemma mem_buffer (w : ℕ) (v : Site L) :
    v ∈ buffer w s0 i0 D T ↔
      ∃ u δ : ℤ, 1 ≤ u ∧ u ≤ (sideLen s0 i0 T.lev : ℤ) - 1 ∧ -(w:ℤ) ≤ δ ∧ δ ≤ w ∧
        v = Pt s0 i0 D T u δ := by
  unfold buffer
  rw [Finset.mem_image]
  have key : ∀ (u δ : ℤ), (if T.vert then ((Pt (L := L) s0 i0 D T u 0).1 + ((δ : ℤ) : ZMod L),
      (Pt (L := L) s0 i0 D T u 0).2) else ((Pt (L := L) s0 i0 D T u 0).1,
      (Pt (L := L) s0 i0 D T u 0).2 + ((δ : ℤ) : ZMod L))) = Pt s0 i0 D T u δ := by
    intro u δ
    unfold Pt pt Φ
    cases T.vert
    · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
    · simp only [if_true, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
  constructor
  · rintro ⟨⟨x, δ⟩, hx, rfl⟩
    rw [Finset.mem_product] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_segInterior] at hx1
    obtain ⟨u, hu1, hu2, rfl⟩ := hx1
    rw [Finset.mem_Icc] at hx2
    exact ⟨u, δ, hu1, hu2, hx2.1, hx2.2, key u δ⟩
  · rintro ⟨u, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨Pt s0 i0 D T u 0, δ⟩, ?_, key u δ⟩
    rw [Finset.mem_product, mem_segInterior, Finset.mem_Icc]
    exact ⟨⟨u, h1, h2, rfl⟩, h3, h4⟩

end Seg

def ringPath (s : ℤ) (n : ℕ) : ℤ × ℤ :=
  if (n : ℤ) = 0 then (1, -1)
  else if (n : ℤ) ≤ s - 2 then ((n : ℤ), -2)
  else if (n : ℤ) = s - 1 then (s - 2, -1)
  else if (n : ℤ) = s then (s - 2, 0)
  else if (n : ℤ) ≤ 2 * s - 2 then (2 * s - 1 - n, 1)
  else (1, 0)

lemma ringPath_adj (s : ℤ) (hs : 3 ≤ s) (n : ℕ) (hn : (n : ℤ) < 2 * s - 1) :
    ((ringPath s (n+1)).1 = (ringPath s n).1 + 1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 - 1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2 + 1) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2 - 1) := by
  unfold ringPath
  push_cast
  split_ifs <;> dsimp only <;> omega

lemma ringPath_bounds (s : ℤ) (hs : 3 ≤ s) (n : ℕ) (hn : (n : ℤ) ≤ 2 * s - 1) :
    1 ≤ (ringPath s n).1 ∧ (ringPath s n).1 ≤ s - 2 ∧ -2 ≤ (ringPath s n).2 ∧ (ringPath s n).2 ≤ 1 ∧
    ((ringPath s n).2 = -1 ∨ (ringPath s n).2 = 0 → (ringPath s n).1 = 1 ∨ (ringPath s n).1 = s - 2) := by
  unfold ringPath
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, fun h => by rcases h with h | h <;> (try simp at h) <;> omega⟩

lemma ringPath_cover (s : ℤ) (hs : 3 ≤ s) (t δ : ℤ) (h1 : 1 ≤ t) (h2 : t ≤ s - 2) (h3 : -2 ≤ δ)
    (h4 : δ ≤ 1) (h5 : ¬ (2 ≤ t ∧ t ≤ s - 3 ∧ -1 ≤ δ ∧ δ ≤ 0)) :
    ∃ n : ℕ, (n : ℤ) ≤ 2 * s - 1 ∧ ringPath s n = (t, δ) := by
  by_cases hδ2 : δ = -2
  · refine ⟨t.toNat, by omega, ?_⟩
    unfold ringPath
    rw [if_neg (by omega), if_pos (by omega)]
    ext <;> simp <;> omega
  by_cases hδ1 : δ = 1
  · refine ⟨(2 * s - 1 - t).toNat, by omega, ?_⟩
    unfold ringPath
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    ext <;> simp <;> omega
  have ht : t = 1 ∨ t = s - 2 := by omega
  have hδ : δ = -1 ∨ δ = 0 := by omega
  rcases hδ with rfl | rfl
  · rcases ht with rfl | rfl
    · exact ⟨0, by omega, by simp [ringPath]⟩
    · refine ⟨(s - 1).toNat, by omega, ?_⟩
      unfold ringPath
      by_cases hs3 : s = 3
      · subst hs3
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rcases ht with rfl | rfl
    · refine ⟨(2 * s - 1).toNat, by omega, ?_⟩
      unfold ringPath
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · refine ⟨s.toNat, by omega, ?_⟩
      unfold ringPath
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma zmod2_aux2 (x y : ZMod 2) : x + y + x = y := by
  revert x y; decide

lemma pauli_self (x : Pauli1) : x + x = 0 := by
  revert x; decide

lemma side_facts (s0 i0 : ℕ) (T : Seg) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (hT : T.Valid i0) :
    3 ≤ sideLen s0 i0 T.lev ∧ sideLen s0 i0 T.lev * 2 ^ T.lev = L ∧
      2 * sideLen s0 i0 T.lev ≤ L := by
  obtain ⟨h1, h2, _, _⟩ := hT
  unfold sideLen
  have hp : 1 ≤ 2 ^ (i0 - T.lev) := Nat.one_le_two_pow
  have e : s0 * 2 ^ (i0 - T.lev) * 2 ^ T.lev = L := by
    rw [mul_assoc, Nat.pow_sub_mul_pow 2 h2, hL]
  refine ⟨by nlinarith, e, ?_⟩
  have h2' : 2 ≤ 2 ^ T.lev := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2 ^ T.lev := Nat.pow_le_pow_right (by norm_num) h1
  rw [← e]; nlinarith

section Seg2
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

lemma corner_Pt (t δ : ℤ) (dx dy : Fin 2) :
    corner (Pt (L := L) s0 i0 D T t δ) dx dy =
      Pt s0 i0 D T (t + if T.vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ))
        (δ + if T.vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ)) := corner_pt _ _ _ _ _ _ _ _

lemma mem_corners_Pt (t δ : ℤ) (v : Site L) (hv : v ∈ plaquetteCorners (Pt s0 i0 D T t δ)) :
    ∃ α β : ℤ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ v = Pt s0 i0 D T (t + α) (δ + β) := by
  unfold plaquetteCorners at hv
  rw [Finset.mem_image] at hv
  obtain ⟨⟨dx, dy⟩, _, rfl⟩ := hv
  rw [corner_Pt]
  have hx : ((dx : ℕ) : ℤ) ≤ 1 := by have := dx.isLt; omega
  have hy : ((dy : ℕ) : ℤ) ≤ 1 := by have := dy.isLt; omega
  refine ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩ <;> split_ifs <;> omega

lemma corner_exists (t δ α β : ℤ) (hα : α = 0 ∨ α = 1) (hβ : β = 0 ∨ β = 1) :
    ∃ dx dy : Fin 2, corner (Pt (L := L) s0 i0 D T t δ) dx dy = Pt s0 i0 D T (t + α) (δ + β) := by
  have key : ∀ x : ℤ, x = 0 ∨ x = 1 → ∃ i : Fin 2, ((i : ℕ) : ℤ) = x := by
    rintro x (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := key α hα
  obtain ⟨j, hj⟩ := key β hβ
  cases hv : T.vert
  · exact ⟨i, j, by rw [corner_Pt, hv]; simp [hi, hj]⟩
  · exact ⟨j, i, by rw [corner_Pt, hv]; simp [hi, hj]⟩

lemma plaq_of_corner (p : Site L) (dx dy : Fin 2) (t δ : ℤ)
    (h : corner p dx dy = Pt s0 i0 D T t δ) :
    ∃ α β : ℤ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ p = Pt s0 i0 D T (t - α) (δ - β) := by
  have hx := dx.isLt
  have hy := dy.isLt
  refine ⟨if T.vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ),
    if T.vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · apply corner_inj p _ dx dy
    rw [h, corner_Pt]
    congr 1 <;> ring

/-- `T̃⁺`: positions `2, …, s - 2` along `T`, offsets `-1, 0, 1`. -/
noncomputable def Ttp : Finset (Site L) :=
  ((Icc (2:ℤ) ((sideLen s0 i0 T.lev : ℤ) - 2)) ×ˢ (Icc (-1:ℤ) 1)).image
    (fun x => Pt s0 i0 D T x.1 x.2)

lemma mem_Ttp (v : Site L) : v ∈ Ttp s0 i0 D T ↔
    ∃ t δ : ℤ, 2 ≤ t ∧ t ≤ (sideLen s0 i0 T.lev : ℤ) - 2 ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
      v = Pt s0 i0 D T t δ := by
  unfold Ttp; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, δ⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
    exact ⟨t, δ, h.1.1, h.1.2, h.2.1, h.2.2, rfl⟩
  · rintro ⟨t, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨t, δ⟩, ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, h4⟩

end Seg2

lemma onLines_Pt (s0 i0 : ℕ) (T : Seg) (hL : L = s0 * 2^i0) (a b c d : ℕ) (u : ℤ) :
    OnLines (L := L) s0 c d (Pt s0 i0 ⟨a, b, c, d⟩ T u 0) := by
  have hdvd : ∀ n : ℕ, s0 ∣ n → ((n : ZMod L)).val % s0 = 0 := by
    intro n hn
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [hL]; exact dvd_mul_right _ _)]
    exact Nat.mod_eq_zero_of_dvd hn
  have hs : s0 ∣ sideLen s0 i0 T.lev := dvd_mul_right _ _
  unfold OnLines
  cases hv : T.vert
  · right
    have : (Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0).2 - ((d : ℕ) : ZMod L) =
        ((b * s0 + T.ky * sideLen s0 i0 T.lev : ℕ) : ZMod L) := by
      simp only [Pt, pt, Φ, origin, hv, Bool.false_eq_true, if_false]
      push_cast; ring
    rw [this]
    exact hdvd _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hs _))
  · left
    have : (Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0).1 - ((c : ℕ) : ZMod L) =
        ((a * s0 + T.kx * sideLen s0 i0 T.lev : ℕ) : ZMod L) := by
      simp only [Pt, pt, Φ, origin, hv, if_true]
      push_cast; ring
    rw [this]
    exact hdvd _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hs _))


lemma synd_f_support (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (hT : T.Valid i0) :
    ∀ g : Gen C L, syndrome C (restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀) g ≠ 0 →
      ∃ n : ℕ, (n:ℤ) ≤ 2 * (sideLen s0 i0 T.lev : ℤ) - 1 ∧
        g.2 = Pt s0 i0 ⟨a, b, c, d⟩ T (ringPath (sideLen s0 i0 T.lev) n).1
          (ringPath (sideLen s0 i0 T.lev) n).2 := by
  obtain ⟨hs3, _, _⟩ := side_facts s0 i0 T hL hs0 hT
  have hsZ : (3:ℤ) ≤ (sideLen s0 i0 T.lev : ℤ) := by exact_mod_cast hs3
  rintro ⟨k, p⟩ hg
  have hex : ∃ i : Qubit L C.q, i.1 ∈ plaquetteCorners p ∧ i.1 ∈ Ttp s0 i0 ⟨a, b, c, d⟩ T := by
    by_contra hne'
    have hne : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p → i.1 ∉ Ttp s0 i0 ⟨a, b, c, d⟩ T :=
      fun i h1 h2 => hne' ⟨i, h1, h2⟩
    apply hg
    rw [syndrome_eq_of_agree _ 0 k p, syndrome_zero]
    · rfl
    · intro i hi
      simp only [restrictTo, if_neg (hne i hi), Pi.zero_apply]
  obtain ⟨i, hic, hiT⟩ := hex
  unfold plaquetteCorners at hic
  rw [Finset.mem_image] at hic
  obtain ⟨⟨dx, dy⟩, _, hcorner⟩ := hic
  rw [mem_Ttp] at hiT
  obtain ⟨t, δ, ht1, ht2, hδ1, hδ2, hv⟩ := hiT
  obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
    plaq_of_corner s0 i0 _ T p dx dy t δ (hcorner.trans hv)
  show ∃ n : ℕ, (n:ℤ) ≤ 2 * (sideLen s0 i0 T.lev : ℤ) - 1 ∧
        p = Pt s0 i0 ⟨a, b, c, d⟩ T (ringPath (sideLen s0 i0 T.lev) n).1
          (ringPath (sideLen s0 i0 T.lev) n).2
  by_cases hin : 2 ≤ t - α ∧ t - α ≤ (sideLen s0 i0 T.lev : ℤ) - 3 ∧ -1 ≤ δ - β ∧ δ - β ≤ 0
  · exfalso
    have h1 : syndrome C (restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀) (k, p) = σ (k, p) := by
      rw [← he₀]
      apply syndrome_eq_of_agree
      intro j hj
      rw [hp] at hj
      obtain ⟨α', β', h1, h2, h3, h4, hj'⟩ := mem_corners_Pt s0 i0 _ T _ _ j.1 hj
      have : j.1 ∈ Ttp s0 i0 ⟨a, b, c, d⟩ T := by
        rw [mem_Ttp]; exact ⟨_, _, by omega, by omega, by omega, by omega, hj'⟩
      simp only [restrictTo, if_pos this]
    rw [h1] at hg
    obtain ⟨dx', dy', hc'⟩ := corner_exists (L := L) s0 i0 ⟨a, b, c, d⟩ T (t - α) (δ - β) 0 (-(δ - β))
      (Or.inl rfl) (by omega)
    apply hσ (k, p) hg dx' dy'
    show OnLines (L := L) s0 c d (corner p dx' dy')
    rw [hp, hc']
    have : δ - β + -(δ - β) = 0 := by ring
    rw [this]
    exact onLines_Pt s0 i0 T hL a b c d _
  · obtain ⟨n, hn, hn'⟩ := ringPath_cover _ hsZ (t - α) (δ - β) (by omega) (by omega) (by omega)
      (by omega) hin
    exact ⟨n, hn, by rw [hp, hn']⟩

lemma not_on_other (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (D : Shift) (T T' : Seg)
    (hT : T.Valid i0) (hlev : T'.lev ≤ T.lev)
    (t δ : ℤ) (ht1 : 1 ≤ t) (ht2 : t ≤ (sideLen s0 i0 T.lev : ℤ) - 1) (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 2)
    (hv : Pt (L := L) s0 i0 D T t δ ∈ segVerts s0 i0 D T') : δ = 0 := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  have hsZ : (3:ℤ) ≤ (sideLen s0 i0 T.lev : ℤ) := by exact_mod_cast hs3
  rw [mem_segVerts] at hv
  obtain ⟨u, hu1, hu2, hu⟩ := hv
  have hss' : sideLen s0 i0 T.lev ∣ sideLen s0 i0 T'.lev := by
    unfold sideLen
    exact mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
  have hsL' : (sideLen s0 i0 T.lev : ℤ) ∣ (L : ℤ) := by
    rw [← hsL]; push_cast; exact dvd_mul_right _ _
  have hss'' : (sideLen s0 i0 T.lev : ℤ) ∣ (sideLen s0 i0 T'.lev : ℤ) :=
    Int.natCast_dvd_natCast.mpr hss'
  set s : ℤ := (sideLen s0 i0 T.lev : ℤ) with hs
  set s' : ℤ := (sideLen s0 i0 T'.lev : ℤ) with hs'
  have kill : ∀ x : ℤ, s ∣ x → -s < x → x < s → x = 0 := fun x hx h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd hx (by rw [abs_lt]; exact ⟨h1, h2⟩)
  unfold Pt pt at hu
  cases hv1 : T.vert <;> cases hv2 : T'.vert <;>
    simp only [hv1, hv2, Bool.false_eq_true, if_false, if_true, Φ_eq_iff] at hu <;>
    push_cast at hu <;> obtain ⟨h1, h2⟩ := hu
  · -- both horizontal
    have h3 : s ∣ (T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + δ) := dvd_trans hsL' h2
    have h4 : s ∣ (T'.ky : ℤ) * s' - (T.ky : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ δ := by
      have e : δ = ((T'.ky : ℤ) * s' - (T.ky : ℤ) * s) - ((T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + δ)) := by ring
      rw [e]; exact dvd_sub h4 h3
    exact kill δ h5 (by omega) (by omega)
  · -- T horizontal, T' vertical
    exfalso
    have h3 : s ∣ (T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + t) := dvd_trans hsL' h1
    have h4 : s ∣ (T'.kx : ℤ) * s' - (T.kx : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ t := by
      have e : t = ((T'.kx : ℤ) * s' - (T.kx : ℤ) * s) - ((T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + t)) := by ring
      rw [e]; exact dvd_sub h4 h3
    have := kill t h5 (by omega) (by omega)
    omega
  · -- T vertical, T' horizontal
    exfalso
    have h3 : s ∣ (T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + t) := dvd_trans hsL' h2
    have h4 : s ∣ (T'.ky : ℤ) * s' - (T.ky : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ t := by
      have e : t = ((T'.ky : ℤ) * s' - (T.ky : ℤ) * s) - ((T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + t)) := by ring
      rw [e]; exact dvd_sub h4 h3
    have := kill t h5 (by omega) (by omega)
    omega
  · -- both vertical
    have h3 : s ∣ (T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + δ) := dvd_trans hsL' h1
    have h4 : s ∣ (T'.kx : ℤ) * s' - (T.kx : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ δ := by
      have e : δ = ((T'.kx : ℤ) * s' - (T.kx : ℤ) * s) - ((T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + δ)) := by ring
      rw [e]; exact dvd_sub h4 h3
    exact kill δ h5 (by omega) (by omega)

lemma weight_le_of_supported {q : ℕ} (e : Err L q) (V : Finset (Site L)) (h : SupportedOn e V) :
    weight e ≤ V.card * q := by
  unfold weight supp
  calc (univ.filter (fun i => e i ≠ 0)).card ≤ (V ×ˢ (univ : Finset (Fin q))).card := by
        apply card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi
        exact mem_product.mpr ⟨h i hi.2, mem_univ _⟩
    _ = V.card * q := by rw [card_product, card_univ, Fintype.card_fin]

lemma card_buffer (w s0 i0 : ℕ) (D : Shift) (T : Seg) :
    (buffer (L := L) w s0 i0 D T).card ≤ (sideLen s0 i0 T.lev - 1) * (2 * w + 1) := by
  unfold buffer
  refine card_image_le.trans ?_
  rw [card_product]
  apply Nat.mul_le_mul
  · unfold segInterior
    refine card_image_le.trans ?_
    simp
  · rw [Int.card_Icc]; omega


theorem main (hS : HasStringOperators C) (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0)
    (a b c d : ℕ) (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (hT : T.Valid i0) :
    ∃ e' : Err L C.q,
        SupportedOn e' (buffer 2 s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome C e' = syndrome C (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤ (5 * C.q : ℝ) * (sideLen s0 i0 T.lev : ℝ) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤ 4 * C.q ∧
        ∀ T' : Seg, T'.Valid i0 → T' ≠ T → T'.lev ≤ T.lev →
          ∀ i : Qubit L C.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T' →
            i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  have hsZ : (3:ℤ) ≤ (sideLen s0 i0 T.lev : ℤ) := by exact_mod_cast hs3
  have hLZ : 2 * (sideLen s0 i0 T.lev : ℤ) ≤ (L : ℤ) := by exact_mod_cast h2s
  obtain ⟨o, ho_supp, ho_synd⟩ := iter_transport hS
    (fun n => Pt s0 i0 ⟨a, b, c, d⟩ T (ringPath (sideLen s0 i0 T.lev) n).1
      (ringPath (sideLen s0 i0 T.lev) n).2)
    (2 * sideLen s0 i0 T.lev - 1)
    (by
      intro n hn
      apply dualAdj_pt
      exact ringPath_adj _ hsZ n (by omega))
    (2 * sideLen s0 i0 T.lev - 1) 0 (by omega) (restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀)
    (by
      intro g hg
      obtain ⟨n, hn, hn'⟩ := synd_f_support s0 i0 hL hs0 a b c d σ hσ e₀ he₀ T hT g hg
      exact ⟨n, Nat.zero_le _, by omega, hn'⟩)
  set f := restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀ with hf
  set e := restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀ with he
  set s : ℤ := (sideLen s0 i0 T.lev : ℤ) with hs
  -- classification of the support of `o + e + f`
  have hA : ∀ i : Qubit L C.q, (o + e + f) i ≠ 0 → ∃ t δ : ℤ, 1 ≤ t ∧ t ≤ s - 1 ∧ -2 ≤ δ ∧
      δ ≤ 2 ∧ i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧
      (δ = 0 → t = 1 ∨ t = 2 ∨ t = s - 2 ∨ t = s - 1) := by
    intro i hi
    by_cases hoi : o i = 0
    · simp only [Pi.add_apply, hoi, zero_add] at hi
      by_cases hiT : i.1 ∈ Ttp s0 i0 ⟨a, b, c, d⟩ T
      · obtain ⟨t, δ, h1, h2, h3, h4, hv⟩ := (mem_Ttp _ _ _ _ _).mp hiT
        refine ⟨t, δ, by omega, by omega, by omega, by omega, hv, fun h0 => ?_⟩
        exfalso
        apply hi
        have hiI : i.1 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T := by
          rw [mem_segInterior]; exact ⟨t, by omega, by omega, by rw [hv, h0]⟩
        simp only [he, hf, restrictTo, if_pos hiI, if_pos hiT]
        exact pauli_self _
      · have hfi : f i = 0 := by simp only [hf, restrictTo, if_neg hiT]
        rw [hfi, add_zero] at hi
        have hiI : i.1 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T := by
          by_contra hn
          apply hi
          simp only [he, restrictTo, if_neg hn]
        obtain ⟨u, hu1, hu2, hv⟩ := (mem_segInterior _ _ _ _ _).mp hiI
        refine ⟨u, 0, hu1, hu2, by omega, by omega, hv, fun _ => ?_⟩
        by_contra hn
        apply hiT
        rw [mem_Ttp]
        exact ⟨u, 0, by omega, by omega, by omega, by omega, hv⟩
    · obtain ⟨n, _, hn, hcorner⟩ := ho_supp i hoi
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := ringPath_bounds _ hsZ n (by omega)
      obtain ⟨α, β, h1, h2, h3, h4, hv⟩ := mem_corners_Pt s0 i0 _ T _ _ i.1 hcorner
      refine ⟨_, _, by omega, by omega, by omega, by omega, hv, fun h0 => ?_⟩
      have := hb5 (by omega)
      omega
  refine ⟨o + e + f, ?_, ?_, ?_, ?_, ?_⟩
  · -- supported on the buffer
    intro i hi
    obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
    rw [mem_buffer]
    exact ⟨t, δ, h1, h2, by push_cast; omega, by push_cast; omega, hv⟩
  · -- same syndrome
    rw [syndrome_add, syndrome_add, ho_synd]
    funext g
    simp only [Pi.add_apply]
    exact zmod2_aux2 _ _
  · -- weight bound
    have h1 := weight_le_of_supported (o + e + f) (buffer 2 s0 i0 ⟨a, b, c, d⟩ T) (by
      intro i hi
      obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
      rw [mem_buffer]
      exact ⟨t, δ, h1, h2, by push_cast; omega, by push_cast; omega, hv⟩)
    have h2 := card_buffer (L := L) 2 s0 i0 ⟨a, b, c, d⟩ T
    have h3 : weight (o + e + f) ≤ 5 * C.q * sideLen s0 i0 T.lev := by
      calc weight (o + e + f) ≤ (buffer 2 s0 i0 ⟨a, b, c, d⟩ T).card * C.q := h1
        _ ≤ (sideLen s0 i0 T.lev - 1) * (2 * 2 + 1) * C.q := Nat.mul_le_mul_right _ h2
        _ ≤ 5 * C.q * sideLen s0 i0 T.lev := by
          have : sideLen s0 i0 T.lev - 1 ≤ sideLen s0 i0 T.lev := Nat.sub_le _ _
          nlinarith
    exact_mod_cast h3
  · -- few qubits on `T`
    set W : Finset (Site L) := (({1, 2, s - 2, s - 1} : Finset ℤ)).image
      (fun t => Pt s0 i0 ⟨a, b, c, d⟩ T t 0) with hW
    have hWc : W.card ≤ 4 := by
      refine card_image_le.trans ?_
      refine (card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
      simp
    have h1 := weight_le_of_supported (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (o + e + f))
      W (by
        intro i hi
        simp only [restrictTo] at hi
        split_ifs at hi with hiV
        · obtain ⟨t, δ, h1, h2, h3, h4, hv, h5⟩ := hA i hi
          obtain ⟨u, hu1, hu2, hu⟩ := (mem_segVerts _ _ _ _ _).mp hiV
          rw [hv] at hu
          unfold Pt at hu
          rw [pt_eq_iff] at hu
          have ht : t = u := eq_of_dvd_of_bound hu.1 (by omega) (by omega)
          have hδ : δ = 0 := eq_of_dvd_of_bound hu.2 (by omega) (by omega)
          rw [hW, Finset.mem_image]
          refine ⟨t, ?_, by rw [hv, hδ]⟩
          have := h5 hδ
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this
        · exact absurd rfl hi)
    have h2 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (o + e + f)) ≤ 4 * C.q :=
      h1.trans (Nat.mul_le_mul_right _ hWc)
    exact_mod_cast h2
  · -- the other segments
    intro T' hT' _ hlev i hi hiV
    obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
    rw [hv] at hiV ⊢
    have hδ := not_on_other s0 i0 hL hs0 ⟨a, b, c, d⟩ T T' hT hlev t δ h1 h2 h3 h4 hiV
    rw [hδ, mem_segVerts]
    exact ⟨t, by omega, by omega, rfl⟩

end L11

theorem solution (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ g β : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ σ : Gen C L → ZMod 2,
        ClearOfLines C s0 c d σ → Patching C s0 i0 c d 2 σ g β := by
  refine ⟨5 * C.q, 4 * C.q, ?_⟩
  intro s0 i0 L _ hL hs0 c d _ _ σ hσ a b _ _ e₀ he₀ T hT
  exact L11.main hC.2.2 s0 i0 hL hs0 a b c d σ hσ e₀ he₀ T hT
