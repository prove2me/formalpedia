-- Prove2me | solution 1 for PvsNP.finite_stencil_rules_embed_in_positive_boolean_rules
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:05.836438+00:00
-- url     : https://prove2.me/submissions/6653db10-e801-4fbb-aee0-eb0d4e163929

import Mathlib

set_option autoImplicit false

namespace PvsNP.MonotoneBlockSimulation

def width (n : ℕ) : ℤ := 2 * n + 4

def rail {n : ℕ} (a : Fin n) : ℤ := 2 * (a.val : ℤ) + 4

theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  omega

theorem rail_bounds {n : ℕ} (a : Fin n) : 4 ≤ rail a ∧ rail a + 1 < width n := by
  have := a.isLt
  unfold rail width
  omega

theorem rail_injective {n : ℕ} : Function.Injective (@rail n) := by
  intro a b h
  apply Fin.ext
  unfold rail at h
  omega

def encode {n : ℕ} (row : ℤ → Fin n) (x : ℤ) : Bool :=
  decide (x % width n = 0 ∨ x % width n = 1 ∨ x % width n = rail (row (x / width n)))

theorem split (x : ℤ) (n : ℕ) : x = width n * (x / width n) + x % width n := by
  rw [Int.emod_def]
  omega

theorem phase_mod {n : ℕ} (i p : ℤ) (lo : 0 ≤ p) (hi : p < width n) :
    (width n * i + p) % width n = p := by
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo hi]

theorem phase_div {n : ℕ} (i p : ℤ) (lo : 0 ≤ p) (hi : p < width n) :
    (width n * i + p) / width n = i := by
  rw [add_comm, Int.add_mul_ediv_left _ _ (ne_of_gt (width_pos n)),
    Int.ediv_eq_zero_of_lt lo hi, zero_add]

theorem encoded_at {n : ℕ} (row : ℤ → Fin n) (i p : ℤ)
    (lo : 0 ≤ p) (hi : p < width n) :
    encode row (width n * i + p) = true ↔ p = 0 ∨ p = 1 ∨ p = rail (row i) := by
  simp only [encode, phase_mod i p lo hi, phase_div i p lo hi, decide_eq_true_eq]

theorem rail_read {n : ℕ} (row : ℤ → Fin n) (i : ℤ) (a : Fin n) :
    encode row (width n * i + rail a) = true ↔ row i = a := by
  obtain ⟨lo, hi⟩ := rail_bounds a
  rw [encoded_at row i (rail a) (by omega) (by omega)]
  constructor
  · rintro (h | h | h)
    · omega
    · omega
    · exact (rail_injective h).symm
  · intro h
    exact Or.inr (Or.inr (by rw [h]))

theorem adjacent_ones {n : ℕ} (row : ℤ → Fin n) (x : ℤ) :
    (encode row x = true ∧ encode row (x + 1) = true) ↔ x % width n = 0 := by
  have bound : 2 < width n := by unfold width; omega
  let p := x % width n
  let i := x / width n
  have hx : x = width n * i + p := split x n
  change _ ↔ p = 0
  constructor
  · rintro ⟨a, b⟩
    have ap : p = 0 ∨ p = 1 ∨ p = rail (row i) := by
      simpa only [encode, decide_eq_true_eq] using a
    rcases ap with first | second | data
    · exact first
    · have hb : encode row (width n * i + 2) = true := by
        rwa [← show x + 1 = width n * i + 2 by omega]
      rw [encoded_at row i 2 (by omega) bound] at hb
      have hlo := (rail_bounds (row i)).1
      omega
    · have upper := (rail_bounds (row i)).2
      have lower := (rail_bounds (row i)).1
      have hnext : x + 1 = width n * i + (p + 1) := by omega
      rw [hnext, encoded_at row i (p + 1) (by omega) (by omega)] at b
      rcases b with b | b | b
      · omega
      · omega
      · unfold rail at data b
        omega
  · intro hp
    have xa : x = width n * i + 0 := by omega
    have xb : x + 1 = width n * i + 1 := by omega
    constructor
    · rw [xa, encoded_at row i 0 (by omega) (by omega)]
      exact Or.inl rfl
    · rw [xb, encoded_at row i 1 (by omega) (by omega)]
      exact Or.inr (Or.inl rfl)

def marker (row : ℤ → Bool) (x p : ℤ) : Prop :=
  row (x - p) = true ∧ row (x - p + 1) = true

theorem marker_spec {n : ℕ} (row : ℤ → Fin n) (x p : ℤ)
    (lo : 0 ≤ p) (hi : p < width n) :
    marker (encode row) x p ↔ x % width n = p := by
  rw [marker, adjacent_ones]
  constructor
  · intro h
    have harg : x = width n * ((x - p) / width n) + p := by
      have base := split (x - p) n
      omega
    rw [harg, phase_mod _ _ lo hi]
  · intro h
    have harg : x - p = width n * (x / width n) + 0 := by
      have base := split x n
      omega
    rw [harg, phase_mod _ _ (by omega) (width_pos n)]

def observes {n k : ℕ} (offsets : Fin k → ℤ) (next : (Fin k → Fin n) → Fin n)
    (row : ℤ → Bool) (x : ℤ) : Prop :=
  marker row x 0 ∨ marker row x 1 ∨
    ∃ out : Fin n, ∃ pattern : Fin k → Fin n,
      next pattern = out ∧ marker row x (rail out) ∧
      ∀ j, row (x - rail out + width n * offsets j + rail (pattern j)) = true

noncomputable def advance {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Bool) (x : ℤ) : Bool := by
  classical
  exact decide (observes offsets next row x)

theorem advance_true {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Bool) (x : ℤ) :
    advance offsets next row x = true ↔ observes offsets next row x := by
  classical
  unfold advance
  simp only [decide_eq_true_eq]

def markerReads (phase : ℤ) : Finset ℤ := {-phase, 1 - phase}

def patternReads {n k : ℕ} (offsets : Fin k → ℤ)
    (out : Fin n) (pattern : Fin k → Fin n) : Finset ℤ :=
  markerReads (rail out) ∪ Finset.univ.image
    (fun j => -rail out + width n * offsets j + rail (pattern j))

def terms {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) : Finset (Finset ℤ) :=
  {markerReads 0, markerReads 1} ∪ Finset.univ.image
    (fun pattern => patternReads offsets (next pattern) pattern)

theorem marker_test (row : ℤ → Bool) (x phase : ℤ) :
    (∀ j ∈ markerReads phase, row (x + j) = true) ↔ marker row x phase := by
  have address : x + (1 - phase) = x - phase + 1 := by omega
  simp only [markerReads, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, marker]
  rw [address, ← sub_eq_add_neg]

theorem pattern_test {n k : ℕ} (offsets : Fin k → ℤ)
    (out : Fin n) (pattern : Fin k → Fin n) (row : ℤ → Bool) (x : ℤ) :
    (∀ j ∈ patternReads offsets out pattern, row (x + j) = true) ↔
      marker row x (rail out) ∧
        ∀ j, row (x - rail out + width n * offsets j + rail (pattern j)) = true := by
  simp only [patternReads, Finset.forall_mem_union, marker_test, Finset.forall_mem_image,
    Finset.mem_univ, forall_const, add_assoc, sub_eq_add_neg]

theorem positive_formula {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Bool) (x : ℤ) :
    advance offsets next row x = true ↔
      ∃ term ∈ terms offsets next, ∀ j ∈ term, row (x + j) = true := by
  rw [advance_true]
  constructor
  · intro h
    rcases h with h | h | ⟨out, pattern, result, guard, good⟩
    · exact ⟨markerReads 0, by simp [terms], (marker_test row x 0).mpr h⟩
    · exact ⟨markerReads 1, by simp [terms], (marker_test row x 1).mpr h⟩
    · subst out
      refine ⟨patternReads offsets (next pattern) pattern, ?_,
        (pattern_test offsets (next pattern) pattern row x).mpr ⟨guard, good⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ pattern))
  · rintro ⟨term, mem, reads⟩
    simp only [terms, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at mem
    rcases mem with (rfl | rfl) | ⟨pattern, rfl⟩
    · exact Or.inl ((marker_test row x 0).mp reads)
    · exact Or.inr (Or.inl ((marker_test row x 1).mp reads))
    · obtain ⟨guard, good⟩ := (pattern_test offsets (next pattern) pattern row x).mp reads
      exact Or.inr (Or.inr ⟨next pattern, pattern, rfl, guard, good⟩)

theorem observes_mono {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row other : ℤ → Bool) (x : ℤ)
    (implies : ∀ y, row y = true → other y = true)
    (yes : observes offsets next row x) : observes offsets next other x := by
  have guards : ∀ p, marker row x p → marker other x p :=
    fun _ ⟨a, b⟩ => ⟨implies _ a, implies _ b⟩
  rcases yes with h | h | ⟨out, pattern, result, guard, good⟩
  · exact Or.inl (guards _ h)
  · exact Or.inr (Or.inl (guards _ h))
  · exact Or.inr (Or.inr ⟨out, pattern, result, guards _ guard, fun j => implies _ (good j)⟩)

def sourceStep {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Fin n) (x : ℤ) : Fin n :=
  next fun j => row (x + offsets j)

theorem simulation {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Fin n) :
    advance offsets next (encode row) = encode (sourceStep offsets next row) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [advance_true]
  let p := x % width n
  let i := x / width n
  have hx : x = width n * i + p := split x n
  have pos := width_pos n
  have wide : 1 < width n := by unfold width; omega
  change observes offsets next (encode row) x ↔
    decide (p = 0 ∨ p = 1 ∨ p = rail (sourceStep offsets next row i)) = true
  rw [decide_eq_true_eq]
  have off : ∀ (out : Fin n) (j : Fin k) (a : Fin n), p = rail out →
      x - rail out + width n * offsets j + rail a =
        width n * (i + offsets j) + rail a := by
    intro out j a phase
    rw [hx, phase, add_sub_cancel_right, mul_add]
  constructor
  · rintro (h | h | ⟨out, pattern, result, guard, good⟩)
    · exact Or.inl ((marker_spec row x 0 (by omega) pos).mp h)
    · exact Or.inr (Or.inl ((marker_spec row x 1 (by omega) wide).mp h))
    · obtain ⟨lo, hi⟩ := rail_bounds out
      have phase : p = rail out := (marker_spec row x (rail out) (by omega) (by omega)).mp guard
      have hpatt : (fun j => row (i + offsets j)) = pattern := by
        funext j
        have g := good j
        rw [off out j (pattern j) phase, rail_read] at g
        exact g
      exact Or.inr (Or.inr (by simpa only [sourceStep, hpatt, result] using phase))
  · rintro (h | h | h)
    · exact Or.inl ((marker_spec row x 0 (by omega) pos).mpr h)
    · exact Or.inr (Or.inl ((marker_spec row x 1 (by omega) wide).mpr h))
    · let out := sourceStep offsets next row i
      let pattern := fun j => row (i + offsets j)
      obtain ⟨lo, hi⟩ := rail_bounds out
      refine Or.inr (Or.inr ⟨out, pattern, rfl,
        (marker_spec row x (rail out) (by omega) (by omega)).mpr h, ?_⟩)
      intro j
      rw [off out j (pattern j) h, rail_read]

theorem simulation_iterate {n k : ℕ} (offsets : Fin k → ℤ)
    (next : (Fin k → Fin n) → Fin n) (row : ℤ → Fin n) (t : ℕ) :
    ((advance offsets next)^[t]) (encode row) = encode (((sourceStep offsets next)^[t]) row) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, simulation]

end PvsNP.MonotoneBlockSimulation

theorem solution {n k : ℕ} (offsets : Fin k → ℤ) (next : (Fin k → Fin n) → Fin n) :
    let width : ℤ := 2 * n + 4
    let encode := fun (row : ℤ → Fin n) (x : ℤ) =>
      decide (x % width = 0 ∨ x % width = 1 ∨
        x % width = 2 * ((row (x / width)).val : ℤ) + 4)
    let source := fun (row : ℤ → Fin n) (x : ℤ) =>
      next (fun j => row (x + offsets j))
    ∃ terms : Finset (Finset ℤ), ∃ update : (ℤ → Bool) → (ℤ → Bool),
      (∀ row x, update row x = true ↔ ∃ term ∈ terms, ∀ j ∈ term, row (x + j) = true) ∧
      (∀ (row : ℤ → Fin n) (t : ℕ), (update^[t]) (encode row) = encode ((source^[t]) row)) := by
  refine ⟨PvsNP.MonotoneBlockSimulation.terms offsets next,
    PvsNP.MonotoneBlockSimulation.advance offsets next, ?_, ?_⟩
  · exact PvsNP.MonotoneBlockSimulation.positive_formula offsets next
  · intro row t
    change ((PvsNP.MonotoneBlockSimulation.advance offsets next)^[t])
        (PvsNP.MonotoneBlockSimulation.encode row) =
      PvsNP.MonotoneBlockSimulation.encode
        (((PvsNP.MonotoneBlockSimulation.sourceStep offsets next)^[t]) row)
    exact PvsNP.MonotoneBlockSimulation.simulation_iterate offsets next row t
