-- Prove2me | solution 1 for RhoMin.arc_cases
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:34:31.111828+00:00
-- url     : https://prove2.me/submissions/b77bc17f-62d5-4809-a4e8-60327478bb74

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

namespace Pieces

theorem offs_zero (P : Pieces) : P.offs 0 = P.p := by simp [offs]

theorem offs_succ (P : Pieces) (j : ℕ) : P.offs (j + 1) = P.offs j + P.r j + 3 := by
  simp only [offs, Finset.sum_range_succ]; omega

theorem offs_le (P : Pieces) {i j : ℕ} (h : i ≤ j) : P.offs i ≤ P.offs j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [offs_succ]; omega
    · rw [show i = j + 1 by omega]

theorem offs_lt (P : Pieces) {i j : ℕ} (h : i < j) : P.offs (i + 1) ≤ P.offs j := P.offs_le h

theorem mem_X (P : Pieces) (x : ℕ) :
    x ∈ P.toData.X ↔ P.p ≤ x ∧ x < P.offs P.K + if P.eps then 1 else 0 := by
  simp [toData]

/-- Every position of the chain lies in a block, or is the appended point. -/
theorem locate (P : Pieces) {u : ℕ} (hu : P.p ≤ u) :
    ∀ K, u < P.offs K → ∃ j < K, P.offs j ≤ u ∧ u < P.offs (j + 1)
  | 0, h => by rw [offs_zero] at h; omega
  | K + 1, h => by
    by_cases h' : u < P.offs K
    · obtain ⟨j, hj, h1⟩ := locate P hu K h'
      exact ⟨j, by omega, h1⟩
    · exact ⟨K, by omega, by omega, h⟩

end Pieces

section gad
variable {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
  (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i') (g0 : g 0 = 0) (glast : g (r - 1) = r - 1)
include hr gin

theorem gadV_lt {k : ℕ} (hk : k < r + 3) : gadV r g k < r + 3 := by
  unfold gadV; split_ifs <;> try omega
  have := gin (k - 2) (by omega); omega

theorem gadV_int {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ r + 1) :
    2 ≤ gadV r g k ∧ gadV r g k ≤ r + 1 := by
  unfold gadV; split_ifs <;> try omega
  have := gin (k - 2) (by omega); omega

/-- Inverting the values at the four special places. -/
theorem gadV_eq_zero {k : ℕ} (hk : k < r + 3) : gadV r g k = 0 ↔ k = 0 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_one {k : ℕ} (hk : k < r + 3) : gadV r g k = 1 ↔ k = r + 2 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_top {k : ℕ} (hk : k < r + 3) : gadV r g k = r + 2 ↔ k = 1 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> try (first | contradiction | omega)
  have := gin (k - 2) (by omega); omega

include ginj g0 in
theorem gadV_eq_two {k : ℕ} (hk : k < r + 3) : gadV r g k = 2 ↔ k = 2 := by
  unfold gadV
  split_ifs with h0 h1 h2 <;> try (constructor <;> intro h <;> first | contradiction | omega)
  constructor
  · intro h
    have := ginj (k - 2) (by omega) 0 (by omega) (by rw [g0]; omega); omega
  · intro h; subst h; simp [g0]

include ginj glast in
theorem gadV_eq_rp1 {k : ℕ} (hk : k < r + 3) : gadV r g k = r + 1 ↔ k = r + 1 := by
  unfold gadV
  split_ifs with h0 h1 h2 <;> try (constructor <;> intro h <;> first | contradiction | omega)
  constructor
  · intro h
    have := ginj (k - 2) (by omega) (r - 1) (by omega) (by rw [glast]; omega); omega
  · intro h; subst h; rw [show r + 1 - 2 = r - 1 by omega, glast]; omega

end gad

/-- **(E) inside one gadget**, oriented: the arcs between two positions of a block (local coordinates). -/
theorem local_arc {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
    (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i') (g0 : g 0 = 0) (glast : g (r - 1) = r - 1)
    {k k' : ℕ} (hk : k < r + 3) (hk' : k' < r + 3)
    (h : ((k + 1 = k' ∨ k' + 1 = k) ∧ k % 2 = 0) ∨
      ((gadV r g k + 1 = gadV r g k' ∨ gadV r g k' + 1 = gadV r g k) ∧ k % 2 = 1)) :
    (2 ≤ k ∧ k ≤ r + 1 ∧ 2 ≤ k' ∧ k' ≤ r + 1) ∨ (k = 0 ∧ k' = 1) ∨ (k = 2 ∧ k' = 1) ∨
      (k = r + 1 ∧ k' = r + 2) ∨ (k = 1 ∧ k' = r + 1) ∨ (k = r + 2 ∧ k' = 0) ∨
      (k = r + 2 ∧ k' = 2) := by
  rcases h with ⟨h, hpar⟩ | ⟨h, hpar⟩
  · omega
  · have l' := gadV_lt hr gin hk'
    have hk3 : k = 1 ∨ k = r + 2 ∨ (3 ≤ k ∧ k ≤ r) := by omega
    rcases hk3 with rfl | rfl | ⟨h3, h4⟩
    · have v1 : gadV r g 1 = r + 2 := (gadV_eq_top hr gin hk).2 rfl
      rw [v1] at h
      have : gadV r g k' = r + 1 := by omega
      have := (gadV_eq_rp1 hr gin ginj glast hk').1 this
      omega
    · have v1 : gadV r g (r + 2) = 1 := (gadV_eq_one hr gin hk).2 rfl
      rw [v1] at h
      rcases h with h | h
      · have := (gadV_eq_two hr gin ginj g0 hk').1 h.symm; omega
      · have := (gadV_eq_zero hr gin hk').1 (by omega); omega
    · have i1 := gadV_int hr gin (k := k) (by omega) (by omega)
      by_cases hk'0 : k' = 0
      · subst hk'0
        have := (gadV_eq_zero hr gin hk').2 rfl; omega
      by_cases hk'1 : k' = 1
      · subst hk'1
        have e := (gadV_eq_top hr gin hk').2 rfl
        have : gadV r g k = r + 1 := by omega
        have := (gadV_eq_rp1 hr gin ginj glast hk).1 this; omega
      by_cases hk'2 : k' = r + 2
      · subst hk'2
        have e := (gadV_eq_one hr gin hk').2 rfl
        have : gadV r g k = 2 := by omega
        have := (gadV_eq_two hr gin ginj g0 hk).1 this; omega
      omega

section fits
variable {f : ℕ → ℕ} {P : Pieces}

theorem offs_even (hF : Fits f P) : ∀ j ≤ P.K, P.offs j % 2 = 0
  | 0, _ => by rw [P.offs_zero]; exact hF.peven
  | j + 1, hj => by
    have := offs_even hF j (by omega)
    have := hF.rodd j (by omega)
    rw [P.offs_succ]; omega

theorem fval (hF : Fits f P) {j : ℕ} (hj : j < P.K) {u : ℕ} (h1 : P.offs j ≤ u)
    (h2 : u < P.offs (j + 1)) : f u = P.offs j + gadV (P.r j) (P.g j) (u - P.offs j) := by
  have := hF.hf j hj (u - P.offs j) (by rw [P.offs_succ] at h2; omega)
  rwa [show P.offs j + (u - P.offs j) = u by omega] at this

theorem ar_crossP {o r u v : ℕ} (ho : o % 2 = 0) (hr : r % 2 = 1) (hu1 : o ≤ u) (hu2 : u < o + r + 3)
    (hv : o + r + 3 ≤ v) (h : (u + 1 = v ∨ v + 1 = u) ∧ u % 2 = 0) : False := by omega

theorem ar_crossV {o F o' F' r : ℕ} (hF : F < r + 3) (hle : o + r + 3 ≤ o')
    (h : o + F + 1 = o' + F' ∨ o' + F' + 1 = o + F) : F = r + 2 ∧ F' = 0 ∧ o' = o + r + 3 := by
  omega

theorem ar_crossP' {o' r' u v : ℕ} (ho : o' % 2 = 0) (hr : r' % 2 = 1) (hv1 : o' ≤ v)
    (hv2 : v < o' + r' + 3) (hu : o' + r' + 3 ≤ u) (h : (u + 1 = v ∨ v + 1 = u) ∧ u % 2 = 0) :
    u = o' + r' + 3 ∧ v = o' + r' + 2 := by omega

theorem ar_crossV' {o F o' F' r' : ℕ} (hF' : F' < r' + 3) (hle : o' + r' + 3 ≤ o)
    (h : o + F + 1 = o' + F' ∨ o' + F' + 1 = o + F) : F = 0 := by omega

end fits
end RhoMin

open RhoMin
variable {f : ℕ → ℕ} {P : Pieces}

theorem solution (hF : Fits f P) {u v : ℕ} (hu : u ∈ P.toData.X) (hv : v ∈ P.toData.X)
    (h : Arc f u v) :
    ∃ j < P.K,
      (P.offs j + 2 ≤ u ∧ u ≤ P.offs j + P.r j + 1 ∧ P.offs j + 2 ≤ v ∧ v ≤ P.offs j + P.r j + 1) ∨
      (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨
      (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2) ∨
      (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j) ∨
      (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2) ∨
      (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2) ∨ (u = P.offs j + 1 ∧ v = P.offs (j + 1)) := by
  rw [Pieces.mem_X] at hu hv
  have loc : ∀ x, P.p ≤ x → x < P.offs P.K + (if P.eps then 1 else 0) →
      (∃ j < P.K, P.offs j ≤ x ∧ x < P.offs (j + 1)) ∨ (x = P.offs P.K ∧ P.eps = true) := by
    intro x h1 h2
    by_cases hx : x < P.offs P.K
    · exact Or.inl (P.locate h1 P.K hx)
    · right
      cases he : P.eps
      · simp [he] at h2; omega
      · simp [he] at h2; exact ⟨by omega, rfl⟩
  unfold Arc PN VN at h
  have hKe := offs_even hF P.K le_rfl
  rcases loc u hu.1 hu.2 with ⟨j, hj, hu1, hu2⟩ | ⟨hu0, he⟩ <;>
    rcases loc v hv.1 hv.2 with ⟨j', hj', hv1, hv2⟩ | ⟨hv0, he'⟩
  · have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    have hfu := fval hF hj hu1 hu2
    have hfv := fval hF hj' hv1 hv2
    have hev := offs_even hF j hj.le
    have hev' := offs_even hF j' hj'.le
    have hr := hF.rodd j hj
    have hr' := hF.rodd j' hj'
    obtain ⟨k, rfl⟩ : ∃ k, u = P.offs j + k := ⟨u - P.offs j, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', v = P.offs j' + k' := ⟨v - P.offs j', by omega⟩
    simp only [Nat.add_sub_cancel_left] at hfu hfv
    have hk : k < P.r j + 3 := by omega
    have hk' : k' < P.r j' + 3 := by omega
    have lu := gadV_lt hr (hF.gin j hj) hk
    have lv := gadV_lt hr' (hF.gin j' hj') hk'
    rw [hfu, hfv] at h
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have hm := P.offs_lt hjj
      rw [hs] at hm
      rcases h with h | ⟨h, _⟩
      · exact (ar_crossP hev hr (Nat.le_add_right _ _) (by omega) (by omega) h).elim
      · obtain ⟨e1, e2, e3⟩ := ar_crossV lu hm h
        have := (gadV_eq_top hr (hF.gin j hj) hk).1 e1
        have := (gadV_eq_zero hr' (hF.gin j' hj') hk').1 e2
        subst_vars
        refine ⟨j, hj, ?_⟩
        iterate 8 right
        exact ⟨rfl, by rw [hs]; omega⟩
    · have := local_arc hr (hF.gin j hj) (hF.ginj j hj) (hF.g0 j hj) (hF.glast j hj) hk hk' (by
        rcases h with ⟨h, hp⟩ | ⟨h, hp⟩
        · left; refine ⟨by omega, by omega⟩
        · right; refine ⟨by omega, by omega⟩)
      refine ⟨j, hj, ?_⟩
      rcases this with ⟨a1, a2, a3, a4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))))
    · have hm := P.offs_lt hjj
      rw [hs'] at hm
      rcases h with h | ⟨h, hp⟩
      · obtain ⟨e1, e2⟩ := ar_crossP' hev' hr' (Nat.le_add_right _ _) (by omega) (by omega) h
        refine ⟨j', hj', ?_⟩
        iterate 7 right
        left; exact ⟨by rw [hs']; omega, by omega⟩
      · have e1 := ar_crossV' lv hm h
        have := (gadV_eq_zero hr (hF.gin j hj) hk).1 e1
        subst this; omega
  · -- v is the appended point
    have hs := P.offs_succ j
    have hfu := fval hF hj hu1 hu2
    have hev := offs_even hF j hj.le
    have hr := hF.rodd j hj
    have hle := P.offs_le (show j + 1 ≤ P.K by omega)
    rw [hs] at hle
    have hfv := hF.heps he'
    subst hv0
    obtain ⟨k, rfl⟩ : ∃ k, u = P.offs j + k := ⟨u - P.offs j, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hfu
    have hk : k < P.r j + 3 := by omega
    have lu := gadV_lt hr (hF.gin j hj) hk
    rw [hfu, hfv] at h
    rcases h with h | ⟨h, _⟩
    · exact (ar_crossP hev hr (Nat.le_add_right _ _) (by omega) hle h).elim
    · obtain ⟨e1, -, e3⟩ := ar_crossV (F' := 0) lu hle (by omega)
      have := (gadV_eq_top hr (hF.gin j hj) hk).1 e1
      subst this
      refine ⟨j, hj, ?_⟩
      iterate 8 right
      exact ⟨rfl, by rw [hs]; omega⟩
  · -- u is the appended point
    have hs' := P.offs_succ j'
    have hev' := offs_even hF j' hj'.le
    have hr' := hF.rodd j' hj'
    have hle := P.offs_le (show j' + 1 ≤ P.K by omega)
    rw [hs'] at hle
    subst hu0
    rcases h with h | ⟨_, hp⟩
    · obtain ⟨e1, e2⟩ := ar_crossP' hev' hr' hv1 (by omega) hle h
      refine ⟨j', hj', ?_⟩
      iterate 7 right
      left; exact ⟨by rw [hs']; omega, e2⟩
    · omega
  · subst hu0; subst hv0
    exfalso; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
