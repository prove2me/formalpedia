-- Prove2me | solution 1 for TTIDecodePTAS.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:10:06.264367+00:00
-- url     : https://prove2.me/submissions/3f2cb9a2-0d68-49e6-a614-6015dbf7fdd5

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



section Gen
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

/-- `[lo, hi] × [-1, 1]` in the coordinates of `T`. -/
noncomputable def Ttp2 (lo hi : ℤ) : Finset (Site L) :=
  ((Icc lo hi) ×ˢ (Icc (-1:ℤ) 1)).image (fun x => Pt s0 i0 D T x.1 x.2)

lemma mem_Ttp2 (lo hi : ℤ) (v : Site L) : v ∈ Ttp2 s0 i0 D T lo hi ↔
    ∃ t δ : ℤ, lo ≤ t ∧ t ≤ hi ∧ -1 ≤ δ ∧ δ ≤ 1 ∧ v = Pt s0 i0 D T t δ := by
  unfold Ttp2; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, δ⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
    exact ⟨t, δ, h.1.1, h.1.2, h.2.1, h.2.2, rfl⟩
  · rintro ⟨t, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨t, δ⟩, ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, h4⟩

end Gen

lemma synd_f_support2 (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (lo hi : ℤ) (hlh : lo ≤ hi + 1) :
    ∀ g : Gen C L, syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) g ≠ 0 →
      ∃ n : ℕ, (n:ℤ) ≤ 2 * (hi - lo + 4) - 1 ∧
        g.2 = Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
          (ringPath (hi - lo + 4) n).2 := by
  have hsZ : (3:ℤ) ≤ hi - lo + 4 := by omega
  rintro ⟨k, p⟩ hg
  have hex : ∃ i : Qubit L C.q, i.1 ∈ plaquetteCorners p ∧
      i.1 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi := by
    by_contra hne'
    have hne : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p →
        i.1 ∉ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi :=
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
  rw [mem_Ttp2] at hiT
  obtain ⟨t, δ, ht1, ht2, hδ1, hδ2, hv⟩ := hiT
  obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
    plaq_of_corner s0 i0 _ T p dx dy t δ (hcorner.trans hv)
  show ∃ n : ℕ, (n:ℤ) ≤ 2 * (hi - lo + 4) - 1 ∧
        p = Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
          (ringPath (hi - lo + 4) n).2
  by_cases hin : lo ≤ t - α ∧ t - α ≤ hi - 1 ∧ -1 ≤ δ - β ∧ δ - β ≤ 0
  · exfalso
    have h1 : syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) (k, p) = σ (k, p) := by
      rw [← he₀]
      apply syndrome_eq_of_agree
      intro j hj
      rw [hp] at hj
      obtain ⟨α', β', h1, h2, h3, h4, hj'⟩ := mem_corners_Pt s0 i0 _ T _ _ j.1 hj
      have : j.1 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi := by
        rw [mem_Ttp2]; exact ⟨_, _, by omega, by omega, by omega, by omega, hj'⟩
      simp only [restrictTo, if_pos this]
    rw [h1] at hg
    obtain ⟨dx', dy', hc'⟩ := corner_exists (L := L) s0 i0 ⟨a, b, c, d⟩ T (t - α) (δ - β) 0
      (-(δ - β)) (Or.inl rfl) (by omega)
    apply hσ (k, p) hg dx' dy'
    show OnLines (L := L) s0 c d (corner p dx' dy')
    rw [hp, hc']
    have : δ - β + -(δ - β) = 0 := by ring
    rw [this]
    exact onLines_Pt s0 i0 T hL a b c d _
  · obtain ⟨n, hn, hn'⟩ := ringPath_cover _ hsZ (t - α - (lo - 2)) (δ - β) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨n, hn, ?_⟩
    rw [hp, hn']
    congr 1; ring

/-- Clearing a block `[lo, hi] × [-1, 1]`: an operator with the syndrome of `e₀` restricted to the
block, supported on the ring around it. -/
lemma patch_interval (hS : HasStringOperators C) (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (lo hi : ℤ) (hlh : lo ≤ hi + 1) :
    ∃ o : Err L C.q,
      syndrome C o = syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) ∧
      ∀ i, o i ≠ 0 → ∃ t δ : ℤ, lo - 1 ≤ t ∧ t ≤ hi + 1 ∧ -2 ≤ δ ∧ δ ≤ 2 ∧
        i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧
        (δ = 0 → t = lo - 1 ∨ t = lo ∨ t = hi ∨ t = hi + 1) := by
  have hsZ : (3:ℤ) ≤ hi - lo + 4 := by omega
  obtain ⟨o, ho_supp, ho_synd⟩ := iter_transport hS
    (fun n => Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
      (ringPath (hi - lo + 4) n).2)
    (2 * (hi - lo + 4) - 1).toNat
    (by
      intro n hn
      apply dualAdj_pt
      have := ringPath_adj _ hsZ n (by omega)
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [h1]; ring, h2⟩
      · right; left; exact ⟨by rw [h1]; ring, h2⟩
      · right; right; left; exact ⟨by rw [h1], h2⟩
      · right; right; right; exact ⟨by rw [h1], h2⟩)
    (2 * (hi - lo + 4) - 1).toNat 0 (by omega)
    (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀)
    (by
      intro g hg
      obtain ⟨n, hn, hn'⟩ := synd_f_support2 s0 i0 hL a b c d σ hσ e₀ he₀ T lo hi hlh g hg
      exact ⟨n, Nat.zero_le _, by omega, hn'⟩)
  refine ⟨o, ho_synd, ?_⟩
  intro i hoi
  obtain ⟨n, _, hn, hcorner⟩ := ho_supp i hoi
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := ringPath_bounds _ hsZ n (by omega)
  obtain ⟨α, β, h1, h2, h3, h4, hv⟩ := mem_corners_Pt s0 i0 _ T _ _ i.1 hcorner
  refine ⟨_, _, by omega, by omega, by omega, by omega, hv, fun h0 => ?_⟩
  have := hb5 (by omega)
  omega


lemma syndrome_sum (K : Finset ℕ) (x : ℕ → Err L C.q) :
    syndrome C (∑ k ∈ K, x k) = ∑ k ∈ K, syndrome C (x k) := by
  refine Finset.induction_on K ?_ ?_
  · simp [syndrome_zero]
  · intro k K hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk, syndrome_add, ih]

lemma weight_add_le {q : ℕ} (x y : Err L q) : weight (x + y) ≤ weight x + weight y := by
  unfold weight supp
  calc (univ.filter (fun i => (x + y) i ≠ 0)).card ≤
        (univ.filter (fun i => x i ≠ 0) ∪ univ.filter (fun i => y i ≠ 0)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
        by_contra h
        rw [not_or, not_not, not_not] at h
        rw [h.1, h.2, add_zero] at hi
        exact hi rfl
    _ ≤ _ := card_union_le _ _

lemma weight_sum_le {q : ℕ} (K : Finset ℕ) (x : ℕ → Err L q) :
    weight (∑ k ∈ K, x k) ≤ ∑ k ∈ K, weight (x k) := by
  refine Finset.induction_on K ?_ ?_
  · simp [weight, supp]
  · intro k K hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (weight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma weight_restrict_le {q : ℕ} (V : Finset (Site L)) (x : Err L q) :
    weight (restrictTo V x) ≤ weight x := by
  unfold weight supp
  apply card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h2 := hi.2
  unfold restrictTo at h2
  split_ifs at h2
  · exact h2
  · exact absurd rfl h2

lemma card_block (s0 i0 : ℕ) (D : Shift) (T : Seg) (x y u v : ℤ) :
    (((Icc x y) ×ˢ (Icc u v)).image (fun z => Pt (L := L) s0 i0 D T z.1 z.2)).card ≤
      (y + 1 - x).toNat * (v + 1 - u).toNat := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc, Int.card_Icc]

end L11

namespace L12P

lemma mem_portalPos_of (m' ℓ : ℕ) (hℓ : 2 * m' ≤ ℓ) (x : ℕ) (hx : x ≤ ℓ)
    (h : (∃ k < m', k * ℓ / (m' - 1) = x ∨ k * ℓ / (m' - 1) + 1 = x ∨ k * ℓ / (m' - 1) - 1 = x) ∨
      x = 2 ∨ x = ℓ - 2) :
    x ∈ portalPos m' ℓ := by
  unfold portalPos
  rw [if_neg (by omega)]
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_range]
  refine ⟨?_, hx⟩
  rcases h with ⟨k, hk, h | h | h⟩ | h | h
  · left; left; left; right; right; exact ⟨k, hk, h⟩
  · left; left; right; exact ⟨k * ℓ / (m' - 1), Or.inr (Or.inr ⟨k, hk, rfl⟩), h⟩
  · left; right; exact ⟨k * ℓ / (m' - 1), Or.inr (Or.inr ⟨k, hk, rfl⟩), h⟩
  · right; left; exact h
  · right; right; exact h

lemma bp_le (m' ℓ k : ℕ) (hm : 2 ≤ m') (hk : k < m') : k * ℓ / (m' - 1) ≤ ℓ := by
  apply Nat.div_le_of_le_mul
  have : k ≤ m' - 1 := by omega
  calc k * ℓ ≤ (m' - 1) * ℓ := Nat.mul_le_mul_right _ this

lemma bp_last (m' ℓ : ℕ) (hm : 2 ≤ m') : (m' - 1) * ℓ / (m' - 1) = ℓ :=
  Nat.mul_div_cancel_left ℓ (by omega)

lemma bp_mono (m' ℓ : ℕ) {j k : ℕ} (h : j ≤ k) : j * ℓ / (m' - 1) ≤ k * ℓ / (m' - 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Positions of a non-portal vertex relative to the base points around it. -/
lemma nonportal (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 2 * m' ≤ ℓ) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ ℓ)
    (hnp : t ∉ portalPos m' ℓ) :
    t * (m' - 1) / ℓ + 1 < m' ∧ (t * (m' - 1) / ℓ) * ℓ / (m' - 1) + 1 < t ∧
      t + 1 < (t * (m' - 1) / ℓ + 1) * ℓ / (m' - 1) ∧ 2 < t ∧ t + 2 < ℓ := by
  have hℓpos : 0 < ℓ := by omega
  have hm1 : 0 < m' - 1 := by omega
  set k := t * (m' - 1) / ℓ with hk
  have h1 : k * ℓ ≤ t * (m' - 1) := Nat.div_mul_le_self _ _
  have h2 : t * (m' - 1) < k * ℓ + ℓ := Nat.lt_div_mul_add hℓpos
  have hk1 : k + 1 < m' := by
    have : k < m' - 1 := by
      rw [hk, Nat.div_lt_iff_lt_mul hℓpos]
      calc t * (m' - 1) < ℓ * (m' - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hm1
        _ = (m' - 1) * ℓ := Nat.mul_comm _ _
    omega
  have hb1 : k * ℓ / (m' - 1) ≤ t := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (m' - 1)]; exact h1)
  have hb2 : t ≤ (k + 1) * ℓ / (m' - 1) := by
    rw [Nat.le_div_iff_mul_le hm1]
    have : (k + 1) * ℓ = k * ℓ + ℓ := by ring
    omega
  have hp : ∀ x, x ≤ ℓ → ((∃ j < m', j * ℓ / (m' - 1) = x ∨ j * ℓ / (m' - 1) + 1 = x ∨
      j * ℓ / (m' - 1) - 1 = x) ∨ x = 2 ∨ x = ℓ - 2) → t ≠ x := by
    intro x hx hxp htx
    subst htx
    exact hnp (mem_portalPos_of m' ℓ hℓ t hx hxp)
  have hbk : k * ℓ / (m' - 1) ≤ ℓ := bp_le m' ℓ k hm (by omega)
  have hbk1 : (k + 1) * ℓ / (m' - 1) ≤ ℓ := bp_le m' ℓ (k + 1) hm hk1
  have n1 := hp (k * ℓ / (m' - 1)) hbk (Or.inl ⟨k, by omega, Or.inl rfl⟩)
  have n2 := hp (k * ℓ / (m' - 1) + 1) (by omega) (Or.inl ⟨k, by omega, Or.inr (Or.inl rfl)⟩)
  have n3 := hp ((k + 1) * ℓ / (m' - 1)) hbk1 (Or.inl ⟨k + 1, hk1, Or.inl rfl⟩)
  have n4 := hp ((k + 1) * ℓ / (m' - 1) - 1) (by omega) (Or.inl ⟨k + 1, hk1, Or.inr (Or.inr rfl)⟩)
  have n5 := hp 1 (by omega) (Or.inl ⟨0, by omega, Or.inr (Or.inl (by simp))⟩)
  have n6 := hp 2 (by omega) (Or.inr (Or.inl rfl))
  have n7 := hp (ℓ - 2) (by omega) (Or.inr (Or.inr rfl))
  have n8 := hp (ℓ - 1) (by omega) (Or.inl ⟨m' - 1, by omega, Or.inr (Or.inr (by rw [bp_last m' ℓ hm]))⟩)
  refine ⟨hk1, by omega, by omega, by omega, by omega⟩

/-- A vertex strictly between two consecutive base points determines their index. -/
lemma kof_eq (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 0 < ℓ) (k u : ℕ) (h1 : k * ℓ / (m' - 1) < u)
    (h2 : u < (k + 1) * ℓ / (m' - 1)) : u * (m' - 1) / ℓ = k := by
  have hm1 : 0 < m' - 1 := by omega
  rw [Nat.div_lt_iff_lt_mul hm1] at h1
  have h2' : (u + 1) * (m' - 1) ≤ (k + 1) * ℓ := (Nat.le_div_iff_mul_le hm1).mp h2
  apply le_antisymm
  · have : u * (m' - 1) / ℓ < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hℓ]
      have : (u + 1) * (m' - 1) = u * (m' - 1) + (m' - 1) := by ring
      omega
    omega
  · rw [Nat.le_div_iff_mul_le hℓ]; omega

/-- Consecutive base points are at most `ℓ/(m'-1) + 1` apart. -/
lemma bp_gap (m' ℓ k : ℕ) (hm : 2 ≤ m') :
    (k + 1) * ℓ / (m' - 1) ≤ k * ℓ / (m' - 1) + ℓ / (m' - 1) + 1 := by
  have hm1 : 0 < m' - 1 := by omega
  have h1 := Nat.lt_div_mul_add (a := k * ℓ) hm1
  have h2 := Nat.lt_div_mul_add (a := ℓ) hm1
  have : (k + 1) * ℓ / (m' - 1) < k * ℓ / (m' - 1) + ℓ / (m' - 1) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hm1]
    have e : (k + 1) * ℓ = k * ℓ + ℓ := by ring
    rw [e, add_mul, add_mul]
    omega
  omega

lemma gap_ge_two (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 2 * m' ≤ ℓ) : 2 ≤ ℓ / (m' - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : 2 * (m' - 1) ≤ 2 * m' := by omega
  omega

end L12P

namespace L12
open L11 L12P

variable {C : TTICode} {L : ℕ} [NeZero L]

theorem main12 (hS : HasStringOperators C) (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0)
    (a b c d m' : ℕ) (hm : 2 ≤ m') (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (hT : T.Valid i0) :
    ∃ e' : Err L C.q,
        SupportedOn e' (buffer 2 s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome C e' = syndrome C (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (∀ i : Qubit L C.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T →
          i.1 ∈ portalVerts s0 i0 ⟨a, b, c, d⟩ m' T) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤
          (1 + 4 * (C.q : ℝ)) * weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤
          (1 + (60 * (C.q : ℝ) ^ 2) * (sideLen s0 i0 T.lev : ℝ) / (portalBound C.q m' : ℝ)) *
            weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  obtain ⟨s, hs⟩ : ∃ s, sideLen s0 i0 T.lev = s := ⟨_, rfl⟩
  have hsZ : (3:ℤ) ≤ (s : ℤ) := by rw [← hs]; exact_mod_cast hs3
  have hLZ : 2 * (s : ℤ) ≤ (L : ℤ) := by rw [← hs]; exact_mod_cast h2s
  have inj : ∀ t δ t' δ' : ℤ, -2 ≤ δ → δ ≤ 2 → -2 ≤ δ' → δ' ≤ 2 → -1 ≤ t → t ≤ s + 1 →
      -1 ≤ t' → t' ≤ s + 1 →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t δ = Pt s0 i0 ⟨a, b, c, d⟩ T t' δ' → t = t' ∧ δ = δ' := by
    intro t δ t' δ' h1 h2 h3 h4 h5 h6 h7 h8 h
    unfold Pt at h
    rw [pt_eq_iff] at h
    exact ⟨eq_of_dvd_of_bound h.1 (by omega) (by omega),
      eq_of_dvd_of_bound h.2 (by omega) (by omega)⟩
  set e := restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀ with he
  have he_supp : ∀ i : Qubit L C.q, e i ≠ 0 →
      ∃ u : ℤ, 1 ≤ u ∧ u ≤ (s:ℤ) - 1 ∧ i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T u 0 := by
    intro i hi
    by_cases hI : i.1 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T
    · obtain ⟨u, h1, h2, h3⟩ := (mem_segInterior _ _ _ _ _).mp hI
      exact ⟨u, h1, by omega, h3⟩
    · exact absurd (by simp only [he, restrictTo, if_neg hI]) hi
  have he_int : ∀ (u : ℤ) (j : Fin C.q), 1 ≤ u → u ≤ (s:ℤ) - 1 →
      e (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) := by
    intro u j h1 h2
    have : Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T := by
      rw [mem_segInterior]; exact ⟨u, h1, by omega, rfl⟩
    simp only [he, restrictTo, if_pos this]
  have hportal : ∀ u : ℤ, 0 ≤ u → u ≤ s → u.toNat ∈ portalPos m' s →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0 ∈ portalVerts s0 i0 ⟨a, b, c, d⟩ m' T := by
    intro u h0 h1 hp
    unfold portalVerts
    rw [Finset.mem_image, hs]
    exact ⟨u.toNat, hp, by rw [segPt_eq_Pt]; congr 1; omega⟩
  have hseg : ∀ v : Site L, v ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T →
      ∃ u : ℤ, 0 ≤ u ∧ u ≤ s ∧ v = Pt s0 i0 ⟨a, b, c, d⟩ T u 0 := by
    intro v hv
    obtain ⟨u, h1, h2, h3⟩ := (mem_segVerts _ _ _ _ _).mp hv
    exact ⟨u, h1, by omega, h3⟩
  by_cases hsm : s < 2 * m'
  · -- every vertex of `T` is a portal: take `e' = e`
    refine ⟨e, ?_, rfl, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, h1, h2, hv⟩ := he_supp i hi
      rw [mem_buffer]; exact ⟨u, 0, h1, by omega, by norm_num, by norm_num, hv⟩
    · intro i hi _
      obtain ⟨u, h1, h2, hv⟩ := he_supp i hi
      rw [hv]
      apply hportal u (by omega) (by omega)
      unfold portalPos; rw [if_pos hsm, Finset.mem_range]; omega
    · have h1 := weight_restrict_le (segVerts s0 i0 ⟨a, b, c, d⟩ T) e
      have h2 : (0:ℝ) ≤ 4 * (C.q : ℝ) * weight e := by positivity
      have h1' : (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e) : ℝ) ≤ weight e := by
        exact_mod_cast h1
      nlinarith
    · have h2 : (0:ℝ) ≤ (60 * (C.q : ℝ) ^ 2) * (sideLen s0 i0 T.lev : ℝ) /
          (portalBound C.q m' : ℝ) := by positivity
      have h3 : (0:ℝ) ≤ weight e := by positivity
      nlinarith
  have hsm' : 2 * m' ≤ s := by omega
  have hm1 : 0 < m' - 1 := by omega
  have hlast : (m' - 1) * s / (m' - 1) = s := bp_last m' s hm
  have hG2 : 2 ≤ s / (m' - 1) := gap_ge_two m' s hm hsm'
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℤ, ∀ k, lo k = max (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℤ,
      ∀ k, hi k = min ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) :=
    ⟨_, fun _ => rfl⟩
  have hch : ∀ k : ℕ, ∃ o : Err L C.q, lo k ≤ hi k + 1 →
      (syndrome C o = syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k)) e₀) ∧
        ∀ i, o i ≠ 0 → ∃ t δ : ℤ, lo k - 1 ≤ t ∧ t ≤ hi k + 1 ∧ -2 ≤ δ ∧ δ ≤ 2 ∧
          i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧
          (δ = 0 → t = lo k - 1 ∨ t = lo k ∨ t = hi k ∨ t = hi k + 1)) := by
    intro k
    by_cases h : lo k ≤ hi k + 1
    · obtain ⟨o, h1, h2⟩ := patch_interval hS s0 i0 hL a b c d σ hσ e₀ he₀ T (lo k) (hi k) h
      exact ⟨o, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose o ho using hch
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Err L C.q,
      ∀ k, F k = restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k)) e₀ := ⟨_, fun _ => rfl⟩
  obtain ⟨Ne, hNe⟩ : ∃ Ne : Finset ℕ, Ne = (Finset.Icc 1 (s - 1)).filter
      (fun t => t ∉ portalPos m' s ∧ ∃ j : Fin C.q, e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset ℕ, K = Ne.image (fun t => t * (m' - 1) / s) := ⟨_, rfl⟩
  have hnp : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ s → t ∉ portalPos m' s →
      t * (m' - 1) / s + 1 < m' ∧ lo (t * (m' - 1) / s) < t ∧ (t : ℤ) < hi (t * (m' - 1) / s) ∧
      2 < t ∧ t + 2 < s := by
    intro t h1 h2 h3
    obtain ⟨n1, n2, n3, n4, n5⟩ := nonportal m' s hm hsm' t h1 h2 h3
    refine ⟨n1, ?_, ?_, n4, n5⟩
    · rw [hlo]; omega
    · rw [hhi]; omega
  have hKf : ∀ k ∈ K, ∃ t : ℕ, t ∈ Ne ∧ t * (m' - 1) / s = k ∧ k + 1 < m' ∧ lo k < t ∧
      (t : ℤ) < hi k ∧ 2 < t ∧ t + 2 < s := by
    intro k hk
    rw [hK, Finset.mem_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    have ht' := ht
    rw [hNe, Finset.mem_filter, Finset.mem_Icc] at ht'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnp t ht'.1.1 (by omega) ht'.2.1
    exact ⟨t, ht, rfl, h1, h2, h3, h4, h5⟩
  have hKb : ∀ k ∈ K, 2 ≤ lo k ∧ hi k ≤ (s : ℤ) - 2 ∧ lo k ≤ hi k + 1 ∧
      hi k - lo k + 1 ≤ ((s / (m' - 1) : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨t, _, _, hk1, hlt, hth, _, _⟩ := hKf k hk
    have hgap := bp_gap m' s k hm
    have e1 := hlo k
    have e2 := hhi k
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hKp : ∀ k ∈ K, ∀ u : ℤ, (u = lo k - 1 ∨ u = lo k ∨ u = hi k ∨ u = hi k + 1) →
      1 ≤ u ∧ u ≤ (s : ℤ) - 1 ∧ u.toNat ∈ portalPos m' s := by
    intro k hk u hu
    obtain ⟨t, _, _, hk1, hlt, hth, ht2, ht3⟩ := hKf k hk
    have hbk : k * s / (m' - 1) ≤ s := bp_le m' s k hm (by omega)
    have hbk1 : (k + 1) * s / (m' - 1) ≤ s := bp_le m' s (k + 1) hm hk1
    have e1 := hlo k
    have e2 := hhi k
    have P1 : 1 ∈ portalPos m' s := mem_portalPos_of m' s hsm' 1 (by omega)
      (Or.inl ⟨0, by omega, Or.inr (Or.inl (by simp))⟩)
    have P2 : 2 ∈ portalPos m' s := mem_portalPos_of m' s hsm' 2 (by omega) (Or.inr (Or.inl rfl))
    have P3 : s - 2 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' (s - 2) (by omega) (Or.inr (Or.inr rfl))
    have P4 : s - 1 ∈ portalPos m' s := mem_portalPos_of m' s hsm' (s - 1) (by omega)
      (Or.inl ⟨m' - 1, by omega, Or.inr (Or.inr (by rw [hlast]))⟩)
    have Q1 : k * s / (m' - 1) ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ hbk (Or.inl ⟨k, by omega, Or.inl rfl⟩)
    have Q2 : k * s / (m' - 1) + 1 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ (by omega) (Or.inl ⟨k, by omega, Or.inr (Or.inl rfl)⟩)
    have Q3 : (k + 1) * s / (m' - 1) ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ hbk1 (Or.inl ⟨k + 1, hk1, Or.inl rfl⟩)
    have Q4 : (k + 1) * s / (m' - 1) - 1 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ (by omega) (Or.inl ⟨k + 1, hk1, Or.inr (Or.inr rfl)⟩)
    have key : ∀ n : ℕ, n ∈ portalPos m' s → u = (n : ℤ) → u.toNat ∈ portalPos m' s := by
      intro n hn hu'; rw [hu']; simpa using hn
    refine ⟨by omega, by omega, ?_⟩
    rcases hu with hu | hu | hu | hu
    · rcases le_total (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 with h | h
      · exact key 1 P1 (by omega)
      · exact key _ Q1 (by omega)
    · rcases le_total (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 with h | h
      · exact key 2 P2 (by omega)
      · exact key _ Q2 (by omega)
    · rcases le_total ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) with h | h
      · exact key _ Q4 (by omega)
      · exact key _ P3 (by omega)
    · rcases le_total ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) with h | h
      · exact key _ Q3 (by omega)
      · exact key _ P4 (by omega)
  have hFsupp : ∀ k, ∀ i, F k i ≠ 0 → ∃ t δ : ℤ, lo k ≤ t ∧ t ≤ hi k ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
      i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧ F k i = e₀ i := by
    intro k i hi'
    rw [hF] at hi' ⊢
    by_cases hI : i.1 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k)
    · obtain ⟨t, δ, h1, h2, h3, h4, hv⟩ := (mem_Ttp2 _ _ _ _ _ _ _).mp hI
      exact ⟨t, δ, h1, h2, h3, h4, hv, by simp only [restrictTo, if_pos hI]⟩
    · exact absurd (by simp only [restrictTo, if_neg hI]) hi'
  have hF_at : ∀ k, ∀ (t : ℤ) (j : Fin C.q), lo k ≤ t → t ≤ hi k →
      F k (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) = e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) := by
    intro k t j h1 h2
    rw [hF]
    have : Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t 0 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k) := by
      rw [mem_Ttp2]; exact ⟨t, 0, h1, h2, by norm_num, by norm_num, rfl⟩
    simp only [restrictTo, if_pos this]
  have hKcard : K.card ≤ weight e := by
    have h1 : K.card ≤ Ne.card := by rw [hK]; exact card_image_le
    have h2 : Ne.card ≤ ((supp e).image Prod.fst).card := by
      have : Ne.card = (Ne.image (fun t : ℕ => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T (t : ℤ) 0)).card := by
        rw [card_image_of_injOn]
        intro t₁ ht₁ t₂ ht₂ heq
        have h1' := ht₁
        have h2' := ht₂
        rw [Finset.mem_coe, hNe, Finset.mem_filter, Finset.mem_Icc] at h1' h2'
        have := inj _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by omega) (by omega) (by omega) heq
        exact_mod_cast this.1
      rw [this]
      apply card_le_card
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨t, ht, rfl⟩ := hv
      rw [hNe, Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨⟨h1, h2⟩, _, j, hj⟩ := ht
      refine ⟨(Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j), ?_, rfl⟩
      rw [supp, Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [he_int t j (by omega) (by omega)]
      exact hj
    have h3 : ((supp e).image Prod.fst).card ≤ (supp e).card := card_image_le
    unfold weight
    omega
  -- `o k` vanishes on non-portal vertices of `T`
  have ho_np : ∀ k ∈ K, ∀ (u : ℤ) (j : Fin C.q), 0 ≤ u → u ≤ s → u.toNat ∉ portalPos m' s →
      o k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = 0 := by
    intro k hk u j h0 h1 hnpu
    by_contra hne
    obtain ⟨_, _, hlh, _⟩ := hKb k hk
    obtain ⟨t, δ, h1', h2', h3', h4', hv, h5'⟩ := ((ho k) hlh).2 _ hne
    obtain ⟨hlo2, hhi2, _, _⟩ := hKb k hk
    have := inj _ _ _ _ (by norm_num) (by norm_num) h3' h4' (by omega) (by omega) (by omega)
      (by omega) hv
    obtain ⟨rfl, hδ⟩ := this
    have := hKp k hk u (h5' hδ.symm)
    exact hnpu this.2.2
  -- `F k` at a non-portal vertex of `T` lives only in the interval of that vertex
  have hF_np : ∀ k ∈ K, ∀ (u : ℤ) (j : Fin C.q), 1 ≤ u → u ≤ (s : ℤ) - 1 →
      u.toNat ∉ portalPos m' s → F k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) ≠ 0 →
      u.toNat * (m' - 1) / s = k := by
    intro k hk u j h0 h1 hnpu hne
    obtain ⟨t, δ, h1', h2', h3', h4', hv, _⟩ := hFsupp k _ hne
    obtain ⟨hlo2, hhi2, _, _⟩ := hKb k hk
    have := inj _ _ _ _ (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hv
    obtain ⟨rfl, _⟩ := this
    have hne1 : u ≠ lo k := fun h => hnpu (hKp k hk u (Or.inr (Or.inl h))).2.2
    have hne2 : u ≠ hi k := fun h => hnpu (hKp k hk u (Or.inr (Or.inr (Or.inl h)))).2.2
    have e1 := hlo k
    have e2 := hhi k
    apply kof_eq m' s hm (by omega) k u.toNat
    · omega
    · omega
  refine ⟨e + ∑ k ∈ K, (o k + F k), ?_, ?_, ?_, ?_, ?_⟩
  · -- supported on the buffer
    intro i hi'
    rw [mem_buffer]
    by_cases hei : e i = 0
    · rw [Pi.add_apply, hei, zero_add, Finset.sum_apply] at hi'
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      obtain ⟨h2lo, hhis, hlh, _⟩ := hKb k hk
      rw [Pi.add_apply] at hk'
      by_cases hoi : o k i = 0
      · rw [hoi, zero_add] at hk'
        obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hFsupp k i hk'
        exact ⟨t, δ, by omega, by omega, by push_cast; omega, by push_cast; omega, hv⟩
      · obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := ((ho k) hlh).2 i hoi
        exact ⟨t, δ, by omega, by omega, by push_cast; omega, by push_cast; omega, hv⟩
    · obtain ⟨u, h1, h2, hv⟩ := he_supp i hei
      exact ⟨u, 0, h1, by omega, by norm_num, by norm_num, hv⟩
  · -- the syndrome
    rw [syndrome_add, syndrome_sum]
    have : ∑ k ∈ K, syndrome C (o k + F k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨_, _, hlh, _⟩ := hKb k hk
      rw [syndrome_add, ((ho k) hlh).1, hF k]
      funext g
      simp only [Pi.add_apply, Pi.zero_apply]
      exact zmod2_self _
    rw [this, add_zero]
  · -- support on `T` only at portals
    rintro ⟨v, j⟩ hi' hiV
    obtain ⟨u, hu0, hus, hv⟩ := hseg v hiV
    simp only at hv ⊢
    subst hv
    by_cases hp : u.toNat ∈ portalPos m' s
    · exact hportal u hu0 hus hp
    · exfalso
      apply hi'
      have P0 : 0 ∈ portalPos m' s :=
        mem_portalPos_of m' s hsm' 0 (by omega) (Or.inl ⟨0, by omega, Or.inl (by simp)⟩)
      have Ps : s ∈ portalPos m' s :=
        mem_portalPos_of m' s hsm' s le_rfl (Or.inl ⟨m' - 1, by omega, Or.inl hlast⟩)
      have hu1 : 1 ≤ u := by
        by_contra h
        apply hp
        have : u.toNat = 0 := by omega
        rw [this]; exact P0
      have hu2 : u ≤ (s:ℤ) - 1 := by
        by_contra h
        apply hp
        have : u.toNat = s := by omega
        rw [this]; exact Ps
      obtain ⟨n1, n2, n3, n4, n5⟩ := hnp u.toNat (by omega) (by omega) hp
      have hu' : ((u.toNat : ℕ) : ℤ) = u := by omega
      rw [hu'] at n2 n3
      rw [Pi.add_apply, Finset.sum_apply, he_int u j hu1 hu2]
      by_cases hk0 : u.toNat * (m' - 1) / s ∈ K
      · rw [Finset.sum_eq_single_of_mem _ hk0]
        · rw [Pi.add_apply, ho_np _ hk0 u j hu0 hus hp, zero_add, hF_at _ u j (by omega) (by omega)]
          exact pauli_self _
        · intro k hk hne
          rw [Pi.add_apply, ho_np k hk u j hu0 hus hp, zero_add]
          by_contra hF0
          exact hne (hF_np k hk u j hu1 hu2 hp hF0).symm
      · rw [Finset.sum_eq_zero]
        · rw [add_zero]
          by_contra hne
          apply hk0
          rw [hK, Finset.mem_image]
          refine ⟨u.toNat, ?_, rfl⟩
          rw [hNe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, hp, j, ?_⟩
          rw [hu']
          exact hne
        · intro k hk
          rw [Pi.add_apply, ho_np k hk u j hu0 hus hp, zero_add]
          by_contra hF0
          exact hk0 ((hF_np k hk u j hu1 hu2 hp hF0) ▸ hk)
  · -- few qubits on `T`
    obtain ⟨W, hW⟩ : ∃ W : Finset (Site L), W = K.biUnion (fun k =>
        (({lo k - 1, lo k, hi k, hi k + 1} : Finset ℤ)).image
          (fun t => Pt s0 i0 ⟨a, b, c, d⟩ T t 0)) := ⟨_, rfl⟩
    have hWc : W.card ≤ K.card * 4 := by
      rw [hW]
      refine card_biUnion_le.trans ?_
      have := Finset.sum_le_card_nsmul K (fun k => ((({lo k - 1, lo k, hi k, hi k + 1} :
        Finset ℤ)).image (fun t => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t 0)).card) 4 (by
          intro k _
          refine card_image_le.trans ?_
          refine (card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
          simp)
      simpa using this
    have hsub : supp (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ⊆
        supp e ∪ (W ×ˢ (univ : Finset (Fin C.q))) := by
      rintro ⟨v, j⟩ hvj
      rw [supp, Finset.mem_filter] at hvj
      obtain ⟨_, hvj⟩ := hvj
      unfold restrictTo at hvj
      split_ifs at hvj with hvV
      · rw [Finset.mem_union]
        by_cases hej : e (v, j) = 0
        · right
          rw [Pi.add_apply, hej, zero_add, Finset.sum_apply] at hvj
          obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvj
          obtain ⟨hlo2, hhi2, hlh, _⟩ := hKb k hk
          rw [Pi.add_apply] at hk'
          obtain ⟨u, hu0, hus, hv⟩ := hseg v hvV
          subst hv
          have hF0 : F k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = 0 := by
            by_contra hne
            obtain ⟨t, δ, h1, h2, h3, h4, hv', hval⟩ := hFsupp k _ hne
            have := inj _ _ _ _ (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) hv'
            obtain ⟨rfl, _⟩ := this
            apply hne
            rw [hval]
            rw [← he_int u j (by omega) (by omega)]
            exact hej
          rw [hF0, add_zero] at hk'
          obtain ⟨t, δ, h1, h2, h3, h4, hv', h5⟩ := ((ho k) hlh).2 _ hk'
          have := inj _ _ _ _ (by norm_num) (by norm_num) h3 h4 (by omega) (by omega) (by omega)
            (by omega) hv'
          obtain ⟨rfl, hδ⟩ := this
          rw [Finset.mem_product]
          refine ⟨?_, mem_univ _⟩
          rw [hW, Finset.mem_biUnion]
          refine ⟨k, hk, ?_⟩
          rw [Finset.mem_image]
          refine ⟨u, ?_, rfl⟩
          have := h5 hδ.symm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this
        · left
          rw [supp, Finset.mem_filter]
          exact ⟨mem_univ _, hej⟩
      · exact absurd rfl hvj
    have h1 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ≤
        weight e + K.card * 4 * C.q := by
      unfold weight
      calc _ ≤ (supp e ∪ (W ×ˢ (univ : Finset (Fin C.q)))).card := card_le_card hsub
        _ ≤ (supp e).card + (W ×ˢ (univ : Finset (Fin C.q))).card := card_union_le _ _
        _ = (supp e).card + W.card * C.q := by rw [card_product, card_univ, Fintype.card_fin]
        _ ≤ (supp e).card + K.card * 4 * C.q := Nat.add_le_add_left (Nat.mul_le_mul_right _ hWc) _
    have h2 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ≤
        weight e + weight e * 4 * C.q :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKcard)) _)
    have h3 : (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) : ℝ)
        ≤ weight e + weight e * 4 * C.q := by exact_mod_cast h2
    calc _ ≤ (weight e : ℝ) + weight e * 4 * C.q := h3
      _ = (1 + 4 * (C.q : ℝ)) * weight e := by ring
  · -- total weight
    have hw1 : weight (e + ∑ k ∈ K, (o k + F k)) ≤ weight e + ∑ k ∈ K, weight (o k + F k) :=
      (weight_add_le _ _).trans (Nat.add_le_add_left (weight_sum_le _ _) _)
    have hw2 : ∀ k ∈ K, weight (o k + F k) ≤ 13 * (s / (m' - 1)) * C.q := by
      intro k hk
      obtain ⟨h2lo, hhis, hlh, hlen⟩ := hKb k hk
      have ho' := ((ho k) hlh).2
      have h1 : weight (o k) ≤ (((Icc (lo k - 1) (hi k + 1)) ×ˢ (Icc (-2:ℤ) 2)).image
          (fun z => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T z.1 z.2)).card * C.q := by
        apply weight_le_of_supported
        intro i hi'
        obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := ho' i hi'
        rw [Finset.mem_image]
        refine ⟨(t, δ), ?_, hv.symm⟩
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨h1, h2⟩, h3, h4⟩
      have h2 : weight (F k) ≤ (Ttp2 (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k)).card * C.q := by
        apply weight_le_of_supported
        intro i hi'
        obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hFsupp k i hi'
        rw [mem_Ttp2]
        exact ⟨t, δ, h1, h2, h3, h4, hv⟩
      have h3 := card_block (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k - 1) (hi k + 1) (-2) 2
      have h4 := card_block (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k) (-1) 1
      have e3 : ((2:ℤ) + 1 - -2).toNat = 5 := by rfl
      have e4 : ((1:ℤ) + 1 - -1).toNat = 3 := by rfl
      rw [e3] at h3
      rw [e4] at h4
      have hA : (hi k + 1 + 1 - (lo k - 1)).toNat ≤ s / (m' - 1) + 2 := by omega
      have hB : (hi k + 1 - lo k).toNat ≤ s / (m' - 1) := by omega
      have h4' : (Ttp2 (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k)).card ≤
          (hi k + 1 - lo k).toNat * 3 := h4
      calc weight (o k + F k) ≤ weight (o k) + weight (F k) := weight_add_le _ _
        _ ≤ (hi k + 1 + 1 - (lo k - 1)).toNat * 5 * C.q + (hi k + 1 - lo k).toNat * 3 * C.q :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ h3))
            (h2.trans (Nat.mul_le_mul_right _ h4'))
        _ ≤ (s / (m' - 1) + 2) * 5 * C.q + (s / (m' - 1)) * 3 * C.q :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB))
        _ ≤ 13 * (s / (m' - 1)) * C.q := by nlinarith
    have hw3 : ∑ k ∈ K, weight (o k + F k) ≤ K.card * (13 * (s / (m' - 1)) * C.q) := by
      have := Finset.sum_le_card_nsmul K (fun k => weight (o k + F k)) _ hw2
      simpa using this
    have hw4 : weight (e + ∑ k ∈ K, (o k + F k)) ≤
        weight e + weight e * (13 * (s / (m' - 1)) * C.q) := by
      calc _ ≤ weight e + ∑ k ∈ K, weight (o k + F k) := hw1
        _ ≤ weight e + K.card * (13 * (s / (m' - 1)) * C.q) := Nat.add_le_add_left hw3 _
        _ ≤ weight e + weight e * (13 * (s / (m' - 1)) * C.q) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hKcard) _
    have hG : (s / (m' - 1)) * (m' - 1) ≤ s := Nat.div_mul_le_self _ _
    have hpb : (portalBound C.q m' : ℝ) = (3 * (m' : ℝ) - 2) * C.q := by
      unfold portalBound
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    have key : (13 * ((s / (m' - 1) : ℕ) : ℝ) * C.q) ≤
        (60 * (C.q : ℝ) ^ 2) * (sideLen s0 i0 T.lev : ℝ) / (portalBound C.q m' : ℝ) := by
      rw [hpb, hs]
      rcases Nat.eq_zero_or_pos C.q with hq | hq
      · rw [hq]; simp
      · have hq' : (0:ℝ) < C.q := by exact_mod_cast hq
        have hm' : (2:ℝ) ≤ m' := by exact_mod_cast hm
        have hden : (0:ℝ) < (3 * (m':ℝ) - 2) * C.q := by nlinarith
        rw [le_div_iff₀ hden]
        have hG' : ((s / (m' - 1) : ℕ) : ℝ) * ((m':ℝ) - 1) ≤ s := by
          have : ((s / (m' - 1) * (m' - 1) : ℕ) : ℝ) ≤ s := by exact_mod_cast hG
          rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
          simpa using this
        have hGnn : (0:ℝ) ≤ ((s / (m' - 1) : ℕ) : ℝ) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hq'.le hq'.le) (sub_nonneg.mpr hG'),
          mul_nonneg (mul_nonneg (mul_nonneg hq'.le hq'.le) hGnn)
            (by linarith : (0:ℝ) ≤ 21 * m' - 34)]
    have hw5 : (weight (e + ∑ k ∈ K, (o k + F k)) : ℝ) ≤
        weight e + weight e * (13 * ((s / (m' - 1) : ℕ) : ℝ) * C.q) := by
      exact_mod_cast hw4
    have hwe : (0:ℝ) ≤ weight e := by positivity
    calc (weight (e + ∑ k ∈ K, (o k + F k)) : ℝ) ≤
          weight e + weight e * (13 * ((s / (m' - 1) : ℕ) : ℝ) * C.q) := hw5
      _ ≤ weight e + weight e * ((60 * (C.q : ℝ) ^ 2) * (sideLen s0 i0 T.lev : ℝ) /
            (portalBound C.q m' : ℝ)) := by gcongr
      _ = _ := by ring

end L12

theorem solution (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ g' β' : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ m' : ℕ, 2 ≤ m' → ∀ σ : Gen C L → ZMod 2,
        ClearOfLines C s0 c d σ → Rerouting C s0 i0 c d 2 m' σ g' β' := by
  refine ⟨60 * (C.q : ℝ) ^ 2, 1 + 4 * (C.q : ℝ), ?_⟩
  intro s0 i0 L _ hL hs0 c d _ _ m' hm σ hσ a b _ _ e₀ he₀ T hT
  exact L12.main12 hC.2.2 s0 i0 hL hs0 a b c d m' hm σ hσ e₀ he₀ T hT
