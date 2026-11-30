-- Prove2me | solution 1 for OpenProblems.QEDE007.noncentral_edge_of_nonconstant
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T23:32:29.66302+00:00
-- url     : https://prove2.me/submissions/82b9b692-4f3a-4991-b308-4b32d1c94ad0

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007
import Definitions.hex_f7.hex_5d.Def_QED_E007_Vortex

namespace OpenProblems.QEDE007
noncomputable section

open Classical

/-! ## Central plaquette coordinate facts -/

lemma plaquette_z {n : ℕ} (h : Fin (n+1)) (k : Fin 4) :
    (plaquette n h k).2.2 = h := by
  fin_cases k <;> simp [plaquette, rot]

lemma plaquette_x_val {n : ℕ} (hn : Odd n) (h : Fin (n+1)) (k : Fin 4) :
    (plaquette n h k).1.val = n/2 ∨ (plaquette n h k).1.val = n/2 + 1 := by
  obtain ⟨r, rfl⟩ := hn
  fin_cases k <;> simp [plaquette, rot, Fin.rev] <;> omega

lemma plaquette_y_val {n : ℕ} (hn : Odd n) (h : Fin (n+1)) (k : Fin 4) :
    (plaquette n h k).2.1.val = n/2 ∨ (plaquette n h k).2.1.val = n/2 + 1 := by
  obtain ⟨r, rfl⟩ := hn
  fin_cases k <;> simp [plaquette, rot, Fin.rev] <;> omega

lemma central_comm {n : ℕ} {i j : Pt n} (hc : IsCentralPlaquetteEdge n i j) :
    IsCentralPlaquetteEdge n j i := by
  obtain ⟨h, hh, k, hcase⟩ := hc
  exact ⟨h, hh, k, hcase.symm⟩

lemma central_z_eq {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hc : IsCentralPlaquetteEdge n i j) : i.2.2 = j.2.2 := by
  obtain ⟨h, hh, k, hcase⟩ := hc
  rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> subst hi <;> subst hj
  · rw [plaquette_z, plaquette_z]
  · rw [plaquette_z, plaquette_z]

lemma central_z_boundary {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hc : IsCentralPlaquetteEdge n i j) :
    i.2.2 = 0 ∨ i.2.2 = Fin.last n := by
  obtain ⟨h, hh, k, hcase⟩ := hc
  rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · subst hi; rw [plaquette_z]; exact hh
  · subst hj; rw [plaquette_z]; exact hh

lemma central_x_val {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hc : IsCentralPlaquetteEdge n i j) :
    i.1.val = n/2 ∨ i.1.val = n/2 + 1 := by
  obtain ⟨h, hh, k, hcase⟩ := hc
  rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · subst hi; exact plaquette_x_val hn h k
  · subst hj; exact plaquette_x_val hn h (k + 1)

lemma central_y_val {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hc : IsCentralPlaquetteEdge n i j) :
    i.2.1.val = n/2 ∨ i.2.1.val = n/2 + 1 := by
  obtain ⟨h, hh, k, hcase⟩ := hc
  rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · subst hi; exact plaquette_y_val hn h k
  · subst hj; exact plaquette_y_val hn h (k + 1)

/-! ## Non-centrality criteria -/

lemma not_central_x_away {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hne : i.1 ≠ j.1)
    (hx : (i.1.val ≤ n/2 ∧ j.1.val ≤ n/2) ∨
          (n/2 + 1 ≤ i.1.val ∧ n/2 + 1 ≤ j.1.val)) :
    ¬ IsCentralPlaquetteEdge n i j := by
  intro hc
  have hi := central_x_val hn hc
  have hj := central_x_val hn (central_comm hc)
  rcases hx with ⟨hix, hjx⟩ | ⟨hix, hjx⟩
  · have hieq : i.1.val = n/2 := by omega
    have hjeq : j.1.val = n/2 := by omega
    exact hne (Fin.ext (by omega))
  · have hieq : i.1.val = n/2 + 1 := by omega
    have hjeq : j.1.val = n/2 + 1 := by omega
    exact hne (Fin.ext (by omega))

lemma not_central_x_of_y_boundary {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {i j : Pt n}
    (hy : i.2.1 = j.2.1) (hyb : i.2.1 = 0 ∨ i.2.1 = Fin.last n) :
    ¬ IsCentralPlaquetteEdge n i j := by
  obtain ⟨r, rfl⟩ := hn
  intro hc
  have hi := central_y_val (⟨r, rfl⟩ : Odd (2*r+1)) hc
  rcases hyb with h0 | hlast
  · have hv : i.2.1.val = 0 := by rw [h0]; rfl
    rcases hi with h | h <;> omega
  · have hv : i.2.1.val = 2*r+1 := by
      rw [hlast]; simp [Fin.last]
    rcases hi with h | h <;> omega

lemma not_central_y_of_x_boundary {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {i j : Pt n}
    (hx : i.1 = j.1) (hxb : i.1 = 0 ∨ i.1 = Fin.last n) :
    ¬ IsCentralPlaquetteEdge n i j := by
  obtain ⟨r, rfl⟩ := hn
  intro hc
  have hi := central_x_val (⟨r, rfl⟩ : Odd (2*r+1)) hc
  rcases hxb with h0 | hlast
  · have hv : i.1.val = 0 := by rw [h0]; rfl
    rcases hi with h | h <;> omega
  · have hv : i.1.val = 2*r+1 := by
      rw [hlast]; simp [Fin.last]
    rcases hi with h | h <;> omega

lemma not_central_of_z_ne {n : ℕ} (hn : Odd n) {i j : Pt n}
    (hz : i.2.2 ≠ j.2.2) : ¬ IsCentralPlaquetteEdge n i j := by
  intro hc
  exact hz (central_z_eq hn hc)

/-! ## Adjacency lemmas -/

lemma adj_comm {n : ℕ} {i j : Pt n} (h : Adj i j) : Adj j i := by
  unfold Adj at *
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  simpa only [abs_sub_comm] using h3

lemma adj_x_of_z_boundary {n : ℕ} (a a' y z : Fin (n+1))
    (h : a'.val = a.val + 1) (hz : z = 0 ∨ z = Fin.last n) :
    Adj ((a, y, z) : Pt n) ((a', y, z) : Pt n) := by
  unfold Adj OnSurface
  rcases hz with rfl | rfl <;> simp [h]

lemma adj_x_of_y_boundary {n : ℕ} (a a' y z : Fin (n+1))
    (h : a'.val = a.val + 1) (hy : y = 0 ∨ y = Fin.last n) :
    Adj ((a, y, z) : Pt n) ((a', y, z) : Pt n) := by
  unfold Adj OnSurface
  rcases hy with rfl | rfl <;> simp [h]

lemma adj_y_of_x_boundary {n : ℕ} (x b b' z : Fin (n+1))
    (h : b'.val = b.val + 1) (hx : x = 0 ∨ x = Fin.last n) :
    Adj ((x, b, z) : Pt n) ((x, b', z) : Pt n) := by
  unfold Adj OnSurface
  rcases hx with rfl | rfl <;> simp [h]

lemma adj_z_of_x_boundary {n : ℕ} (x y c c' : Fin (n+1))
    (h : c'.val = c.val + 1) (hx : x = 0 ∨ x = Fin.last n) :
    Adj ((x, y, c) : Pt n) ((x, y, c') : Pt n) := by
  unfold Adj OnSurface
  rcases hx with rfl | rfl <;> simp [h]

lemma adj_z_of_y_boundary {n : ℕ} (x y c c' : Fin (n+1))
    (h : c'.val = c.val + 1) (hy : y = 0 ∨ y = Fin.last n) :
    Adj ((x, y, c) : Pt n) ((x, y, c') : Pt n) := by
  unfold Adj OnSurface
  rcases hy with rfl | rfl <;> simp [h]

/-! ## Paths -/

def SafeAdj {n : ℕ} (i j : Pt n) : Prop := Adj i j ∧ ¬ IsCentralPlaquetteEdge n i j

abbrev SafePath {n : ℕ} (i j : Pt n) : Prop := Relation.ReflTransGen SafeAdj i j

lemma eq_of_safe_path {n : ℕ} {x : Pt n → ℝ}
    (h : ∀ i j : Pt n, SafeAdj i j → x i = x j) :
    ∀ {i j : Pt n}, SafePath i j → x i = x j := by
  intro i j hp
  induction hp with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (h _ _ hstep)

lemma line_path {n : ℕ} (f : ℕ → Pt n) {N : ℕ}
    (hstep : ∀ k : ℕ, k < N → SafeAdj (f k) (f (k+1))) :
    SafePath (f 0) (f N) := by
  induction N with
  | zero => exact Relation.ReflTransGen.refl
  | succ N ih =>
    exact (ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self N)))).tail
      (hstep N (Nat.lt_succ_self N))

lemma path_x_down_top {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {p : Pt n}
    (hz : p.2.2 = 0 ∨ p.2.2 = Fin.last n)
    (hx : p.1.val ≤ n/2) :
    SafePath p ((0 : Fin (n+1)), p.2.1, p.2.2) := by
  let f : ℕ → Pt n := fun k =>
    (⟨p.1.val - k, by omega⟩, p.2.1, p.2.2)
  have hpath : SafePath (f 0) (f p.1.val) := by
    refine line_path f (N := p.1.val) ?_
    intro k hk
    constructor
    · apply adj_comm
      apply adj_x_of_z_boundary
        (a := (⟨p.1.val - (k+1), by omega⟩ : Fin (n+1)))
        (a' := (⟨p.1.val - k, by omega⟩ : Fin (n+1)))
        (y := p.2.1) (z := p.2.2)
      · simp
        omega
      · exact hz
    · apply not_central_x_away hn
      · intro h
        have hv := congrArg Fin.val h
        simp [f] at hv
        omega
      · left
        constructor <;> simp [f] <;> omega
  have h0 : f 0 = p := by
    ext <;> simp [f]
  have hN : f p.1.val = ((0 : Fin (n+1)), p.2.1, p.2.2) := by
    ext <;> simp [f]
  simpa [h0, hN] using hpath

lemma path_x_up_top {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {p : Pt n}
    (hz : p.2.2 = 0 ∨ p.2.2 = Fin.last n)
    (hx : n/2 + 1 ≤ p.1.val) :
    SafePath p ((Fin.last n), p.2.1, p.2.2) := by
  let N : ℕ := n - p.1.val
  let f : ℕ → Pt n := fun k =>
    (⟨n - (N - k), by omega⟩, p.2.1, p.2.2)
  have hpath : SafePath (f 0) (f N) := by
    refine line_path f (N := N) ?_
    intro k hk
    have hkN : k < N := hk
    constructor
    · apply adj_x_of_z_boundary
        (a := (⟨n - (N - k), by omega⟩ : Fin (n+1)))
        (a' := (⟨n - (N - (k+1)), by omega⟩ : Fin (n+1)))
        (y := p.2.1) (z := p.2.2)
      · simp
        omega
      · exact hz
    · apply not_central_x_away hn
      · intro h
        have hv := congrArg Fin.val h
        simp [f] at hv
        omega
      · right
        constructor <;> simp [f] <;> omega
  have h0 : f 0 = p := by
    ext <;> simp [f, N]
    omega
  have hN : f N = ((Fin.last n), p.2.1, p.2.2) := by
    ext <;> simp [f, N]
  simpa [h0, hN] using hpath

lemma path_x_down_y_boundary {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {p : Pt n}
    (hy : p.2.1 = 0 ∨ p.2.1 = Fin.last n) :
    SafePath p ((0 : Fin (n+1)), p.2.1, p.2.2) := by
  let f : ℕ → Pt n := fun k =>
    (⟨p.1.val - k, by omega⟩, p.2.1, p.2.2)
  have hpath : SafePath (f 0) (f p.1.val) := by
    refine line_path f (N := p.1.val) ?_
    intro k hk
    constructor
    · apply adj_comm
      apply adj_x_of_y_boundary
        (a := (⟨p.1.val - (k+1), by omega⟩ : Fin (n+1)))
        (a' := (⟨p.1.val - k, by omega⟩ : Fin (n+1)))
        (y := p.2.1) (z := p.2.2)
      · simp
        omega
      · exact hy
    · apply not_central_x_of_y_boundary hn h3
      · rfl
      · exact hy
  have h0 : f 0 = p := by
    ext <;> simp [f]
  have hN : f p.1.val = ((0 : Fin (n+1)), p.2.1, p.2.2) := by
    ext <;> simp [f]
  simpa [h0, hN] using hpath

lemma path_y_down_x_boundary {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {p : Pt n}
    (hx : p.1 = 0 ∨ p.1 = Fin.last n) :
    SafePath p (p.1, (0 : Fin (n+1)), p.2.2) := by
  let f : ℕ → Pt n := fun k =>
    (p.1, ⟨p.2.1.val - k, by omega⟩, p.2.2)
  have hpath : SafePath (f 0) (f p.2.1.val) := by
    refine line_path f (N := p.2.1.val) ?_
    intro k hk
    constructor
    · apply adj_comm
      apply adj_y_of_x_boundary
        (x := p.1)
        (b := (⟨p.2.1.val - (k+1), by omega⟩ : Fin (n+1)))
        (b' := (⟨p.2.1.val - k, by omega⟩ : Fin (n+1)))
        (z := p.2.2)
      · simp
        omega
      · exact hx
    · apply not_central_y_of_x_boundary hn h3
      · rfl
      · exact hx
  have h0 : f 0 = p := by
    ext <;> simp [f]
  have hN : f p.2.1.val = (p.1, (0 : Fin (n+1)), p.2.2) := by
    ext <;> simp [f]
  simpa [h0, hN] using hpath

lemma path_z_down_x_boundary {n : ℕ} (hn : Odd n) {p : Pt n}
    (hx : p.1 = 0 ∨ p.1 = Fin.last n) :
    SafePath p (p.1, p.2.1, (0 : Fin (n+1))) := by
  let f : ℕ → Pt n := fun k =>
    (p.1, p.2.1, ⟨p.2.2.val - k, by omega⟩)
  have hpath : SafePath (f 0) (f p.2.2.val) := by
    refine line_path f (N := p.2.2.val) ?_
    intro k hk
    constructor
    · apply adj_comm
      apply adj_z_of_x_boundary
        (x := p.1) (y := p.2.1)
        (c := (⟨p.2.2.val - (k+1), by omega⟩ : Fin (n+1)))
        (c' := (⟨p.2.2.val - k, by omega⟩ : Fin (n+1)))
      · simp
        omega
      · exact hx
    · apply not_central_of_z_ne hn
      intro h
      have hv := congrArg Fin.val h
      simp [f] at hv
      omega
  have h0 : f 0 = p := by
    ext <;> simp [f]
  have hN : f p.2.2.val = (p.1, p.2.1, (0 : Fin (n+1))) := by
    ext <;> simp [f]
  simpa [h0, hN] using hpath

lemma path_to_corner {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {p : Pt n}
    (hp : OnSurface p) :
    SafePath p ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
  rcases hp with hx0 | hxlast | hy0 | hylast | hz0 | hzlast
  · -- p on the face x = 0
    have h1 := path_y_down_x_boundary hn h3 (p := p) (Or.inl hx0)
    have h2 : SafePath (p.1, (0 : Fin (n+1)), p.2.2)
        ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
      simpa [hx0] using path_z_down_x_boundary hn
        (p := (p.1, (0 : Fin (n+1)), p.2.2)) (Or.inl hx0)
    exact h1.trans h2
  · -- p on the face x = n
    have h1 := path_y_down_x_boundary hn h3 (p := p) (Or.inr hxlast)
    have h2 : SafePath (p.1, (0 : Fin (n+1)), p.2.2)
        ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
      simpa [hxlast] using path_z_down_x_boundary hn
        (p := (p.1, (0 : Fin (n+1)), p.2.2)) (Or.inr hxlast)
    have h3' := path_x_down_y_boundary hn h3
      (p := ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1)))) (Or.inl rfl)
    exact h1.trans (h2.trans h3')
  · -- p on the face y = 0, x and z arbitrary
    have h1 := path_x_down_y_boundary hn h3 (p := p) (Or.inl hy0)
    have h2 := path_y_down_x_boundary hn h3 (p := ((0 : Fin (n+1)), p.2.1, p.2.2)) (Or.inl rfl)
    have h3' : SafePath ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)
        ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
      simpa using path_z_down_x_boundary hn
        (p := ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)) (Or.inl rfl)
    exact h1.trans (h2.trans h3')
  · -- p on the face y = n
    have h1 := path_x_down_y_boundary hn h3 (p := p) (Or.inr hylast)
    have h2 := path_y_down_x_boundary hn h3 (p := ((0 : Fin (n+1)), p.2.1, p.2.2)) (Or.inl rfl)
    have h3' : SafePath ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)
        ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
      simpa using path_z_down_x_boundary hn
        (p := ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)) (Or.inl rfl)
    exact h1.trans (h2.trans h3')
  · -- p on the face z = 0
    by_cases hxle : p.1.val ≤ n/2
    · have h1 := path_x_down_top hn h3 (p := p) (Or.inl hz0) hxle
      have h2 := path_y_down_x_boundary hn h3 (p := ((0 : Fin (n+1)), p.2.1, p.2.2)) (Or.inl rfl)
      have h3' : SafePath ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)
          ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
        simpa using path_z_down_x_boundary hn
          (p := ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)) (Or.inl rfl)
      exact h1.trans (h2.trans h3')
    · have hxge : n/2 + 1 ≤ p.1.val := by omega
      have h1 := path_x_up_top hn h3 (p := p) (Or.inl hz0) hxge
      have h2 := path_y_down_x_boundary hn h3 (p := ((Fin.last n), p.2.1, p.2.2)) (Or.inr rfl)
      have h3' : SafePath ((Fin.last n), (0 : Fin (n+1)), p.2.2)
          ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
        simpa using path_z_down_x_boundary hn
          (p := ((Fin.last n), (0 : Fin (n+1)), p.2.2)) (Or.inr rfl)
      have h4 := path_x_down_y_boundary hn h3
        (p := ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1)))) (Or.inl rfl)
      exact h1.trans (h2.trans (h3'.trans h4))
  · -- p on the face z = n
    by_cases hxle : p.1.val ≤ n/2
    · have h1 := path_x_down_top hn h3 (p := p) (Or.inr hzlast) hxle
      have h2 := path_y_down_x_boundary hn h3 (p := ((0 : Fin (n+1)), p.2.1, p.2.2)) (Or.inl rfl)
      have h3' : SafePath ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)
          ((0 : Fin (n+1)), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
        simpa using path_z_down_x_boundary hn
          (p := ((0 : Fin (n+1)), (0 : Fin (n+1)), p.2.2)) (Or.inl rfl)
      exact h1.trans (h2.trans h3')
    · have hxge : n/2 + 1 ≤ p.1.val := by omega
      have h1 := path_x_up_top hn h3 (p := p) (Or.inr hzlast) hxge
      have h2 := path_y_down_x_boundary hn h3 (p := ((Fin.last n), p.2.1, p.2.2)) (Or.inr rfl)
      have h3' : SafePath ((Fin.last n), (0 : Fin (n+1)), p.2.2)
          ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1))) := by
        simpa using path_z_down_x_boundary hn
          (p := ((Fin.last n), (0 : Fin (n+1)), p.2.2)) (Or.inr rfl)
      have h4 := path_x_down_y_boundary hn h3
        (p := ((Fin.last n), (0 : Fin (n+1)), (0 : Fin (n+1)))) (Or.inl rfl)
      exact h1.trans (h2.trans (h3'.trans h4))

lemma constant_on_surface_of_safe {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n)
    {x : Pt n → ℝ} (h : ∀ i j : Pt n, SafeAdj i j → x i = x j) :
    ∀ i j : Pt n, OnSurface i → OnSurface j → x i = x j := by
  intro i j hi hj
  have hi' := eq_of_safe_path h (path_to_corner hn h3 hi)
  have hj' := eq_of_safe_path h (path_to_corner hn h3 hj)
  exact hi'.trans hj'.symm

end
end OpenProblems.QEDE007

open OpenProblems.QEDE007

theorem solution (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n)
    (x : Pt n → ℝ)
    (hx : ∃ i j : Pt n, OnSurface i ∧ OnSurface j ∧ x i ≠ x j) :
    ∃ i j : Pt n, OnSurface i ∧ OnSurface j ∧ Adj i j ∧
      ¬ IsCentralPlaquetteEdge n i j ∧ x i ≠ x j := by
  by_contra h
  push_neg at h
  have hsafe : ∀ i j : Pt n, SafeAdj i j → x i = x j := by
    intro i j hij
    exact h i j hij.1.1 hij.1.2.1 hij.1 hij.2
  obtain ⟨i, j, hi, hj, hne⟩ := hx
  exact hne (constant_on_surface_of_safe hn h3 hsafe i j hi hj)
