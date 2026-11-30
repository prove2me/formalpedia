-- Prove2me | solution 1 for KnotsInsideFractals.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T02:46:37.607019+00:00
-- url     : https://prove2.me/submissions/ced28b2f-94dd-499d-bddb-24fb43e03676

import Mathlib
import Definitions.hex_f9.hex_28.Def_KnotsInsideFractals_fractals
import Definitions.hex_d2.hex_db.Def_KnotsInsideFractals_knots

open Set KnotsInsideFractals

namespace Sol_KIF_lemma1
open KnotsInsideFractals
attribute [local instance] KnotsInsideFractals.instDecidableEqProdR3Real

/-- Scale a cube by `1/3` and translate it into sub-position `p`. -/
noncomputable def T (p : Fin 3 → Fin 3) (cs : R3 × ℝ) : R3 × ℝ :=
  ((1/3 : ℝ) • (cs.1 + posVec p), cs.2 / 3)

lemma T_mem (p : Fin 3 → Fin 3) (hp : p ∈ keptPositions) :
    ∀ n, ∀ cs ∈ mengerCubes n, T p cs ∈ mengerCubes (n+1) := by
  intro n
  induction n with
  | zero =>
    intro cs hcs
    rw [mengerCubes.eq_1, Finset.mem_singleton] at hcs
    subst hcs
    rw [mengerCubes.eq_2, mengerCubes.eq_1, Finset.singleton_biUnion, Finset.mem_image]
    refine ⟨p, hp, ?_⟩
    simp only [T, zero_add]
  | succ n ih =>
    intro cs hcs
    rw [mengerCubes.eq_2, Finset.mem_biUnion] at hcs
    obtain ⟨cs', hcs', hq⟩ := hcs
    rw [Finset.mem_image] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    rw [mengerCubes.eq_2, Finset.mem_biUnion]
    refine ⟨T p cs', ih cs' hcs', ?_⟩
    rw [Finset.mem_image]
    refine ⟨q, hq, ?_⟩
    simp only [T, Prod.mk.injEq]
    constructor
    · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · trivial

lemma T_box (p : Fin 3 → Fin 3) (cs : R3 × ℝ) (v : R3) (hv : v ∈ box cs.1 cs.2) :
    (1/3 : ℝ) • (v + posVec p) ∈ box (T p cs).1 (T p cs).2 := by
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at hv ⊢
  intro i
  obtain ⟨h1, h2⟩ := hv i
  simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith

lemma cantor_succ {n : ℕ} {x : ℝ} (hx : x ∈ cantor (n+1)) :
    ∃ x' ∈ cantor n, ∃ a : Fin 3, a ≠ 1 ∧ x = (x' + ((a : ℕ) : ℝ)) / 3 := by
  rw [cantor.eq_2] at hx
  rcases hx with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
  · exact ⟨x', hx', 0, by decide, by simp⟩
  · exact ⟨x', hx', 2, by decide, by simp⟩

lemma unit_split {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ z' ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin 3, z = (z' + ((k : ℕ) : ℝ)) / 3 := by
  obtain ⟨h0, h1⟩ := hz
  by_cases ha : z ≤ 1/3
  · exact ⟨3 * z, ⟨by linarith, by linarith⟩, 0, by simp only [show ((0:Fin 3):ℕ) = 0 from rfl]; push_cast; ring⟩
  by_cases hb : z ≤ 2/3
  · exact ⟨3 * z - 1, ⟨by linarith, by linarith⟩, 1, by simp only [show ((1:Fin 3):ℕ) = 1 from rfl]; push_cast; ring⟩
  · exact ⟨3 * z - 2, ⟨by linarith, by linarith⟩, 2, by simp only [show ((2:Fin 3):ℕ) = 2 from rfl]; push_cast; ring⟩

lemma kept_abk : ∀ a b k : Fin 3, a ≠ 1 → b ≠ 1 → keptPos ![a, b, k] := by
  decide

lemma main (n : ℕ) : ∀ x y z : ℝ, x ∈ cantor n → y ∈ cantor n → z ∈ Set.Icc (0:ℝ) 1 →
    (![x, y, z] : R3) ∈ menger n := by
  induction n with
  | zero =>
    intro x y z hx hy hz
    rw [cantor.eq_1] at hx hy
    simp only [menger, Set.mem_iUnion]
    refine ⟨(0, 1), by simp [mengerCubes], ?_⟩
    simp only [box, Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    fin_cases i <;> simpa using ‹_›
  | succ n ih =>
    intro x y z hx hy hz
    obtain ⟨x', hx', a, ha, rfl⟩ := cantor_succ hx
    obtain ⟨y', hy', b, hb, rfl⟩ := cantor_succ hy
    obtain ⟨z', hz', k, rfl⟩ := unit_split hz
    have h := ih x' y' z' hx' hy' hz'
    simp only [menger, Set.mem_iUnion] at h ⊢
    obtain ⟨cs, hcs, hv⟩ := h
    have hp : ![a, b, k] ∈ keptPositions := by
      simp only [keptPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact kept_abk a b k ha hb
    refine ⟨T ![a, b, k] cs, T_mem _ hp n cs hcs, ?_⟩
    have := T_box ![a, b, k] cs _ hv
    convert this using 1
    ext i
    fin_cases i <;> simp [posVec, smul_eq_mul, Matrix.vecHead, Matrix.vecTail] <;> ring

end Sol_KIF_lemma1

open Set KnotsInsideFractals in
theorem solution (x y : ℝ) (h : (x, y) ∈ cantorDust) (z : ℝ) (hz : z ∈ Set.Icc 0 1) :
    (![x, y, z] : R3) ∈ mengerSet := by
  obtain ⟨hx, hy⟩ := h
  simp only [KnotsInsideFractals.cantorSet, Set.mem_iInter] at hx hy
  simp only [mengerSet, Set.mem_iInter]
  intro n
  exact Sol_KIF_lemma1.main n x y z (hx n) (hy n) hz
