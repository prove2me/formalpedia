-- Prove2me | solution 1 for NullConeRadiative.spherical_real_frequency_sublevels
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:05:50.023218+00:00
-- url     : https://prove2.me/submissions/be6986a9-bb6e-4cee-9596-2d151b917739

import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Theorems.hex_ee.hex_bd.Thm_NullConeRadiative_spherical_mode_count_cubic_remainder

open Finset

theorem solution :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    (∀ i, 1 ≤ ω i) ∧ ∃ S : ℝ → Finset Mode,
      (∀ x i, i ∈ S x ↔ ω i ≤ x) ∧
      ∀ x ≥ 0, |3*((S x).card:ℝ) - 4*x^3| ≤ 200*(x+1)^2 := by
  classical
  intro Mode ω
  have sqmode (i : Mode) : (ω i)^2 = (((i.1+1)^2 + (i.2.1+1)*(i.2.1+4) : ℕ):ℝ) := by
    dsimp [ω]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have positive (i : Mode) : 0 ≤ ω i := Real.sqrt_nonneg _
  refine ⟨fun i => ?_, ?_⟩
  · have hi := sqmode i
    push_cast at hi
    nlinarith [positive i, sq_nonneg (i.1:ℝ), sq_nonneg (i.2.1:ℝ),
      Nat.cast_nonneg (α:=ℝ) i.1,Nat.cast_nonneg (α:=ℝ) i.2.1]
  let A := fun (m : ℕ) => (range (Nat.sqrt m)).filter (fun q => (q+1)*(q+4) ≤ m)
  let F := fun N : ℕ => (range N).sigma (fun k =>
    (A (N^2-(k+1)^2)).sigma (fun q => (univ : Finset (Fin (2*(q+2)+1) × Fin 2))))
  have mem (N : ℕ) (i : Mode) : i ∈ F N ↔ ω i ≤ (N:ℝ) := by
    obtain ⟨k,q,d⟩ := i
    have phys : ω ⟨k,⟨q,d⟩⟩ ≤ (N:ℝ) ↔ (k+1)^2 + (q+1)*(q+4) ≤ N^2 := by
      rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,←sqmode ⟨k,⟨q,d⟩⟩]
      exact (sq_le_sq₀ (positive _) (Nat.cast_nonneg N)).symm
    rw [phys]
    constructor
    · intro member
      obtain ⟨radial,angular⟩ := Finset.mem_sigma.mp member
      have hk : k < N := mem_range.mp radial
      have h : (q+1)*(q+4) ≤ N^2-(k+1)^2 := (mem_filter.mp (Finset.mem_sigma.mp angular).1).2
      have hk' := Nat.pow_le_pow_left (by omega : k+1 ≤ N) 2
      omega
    · intro h
      have hk : k+1 ≤ N := (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
      have hb : (q+1)*(q+4) ≤ N^2-(k+1)^2 := by omega
      have hq : q+1 ≤ Nat.sqrt (N^2-(k+1)^2) := Nat.le_sqrt'.mpr (le_trans (by nlinarith) hb)
      exact Finset.mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_of_succ_le hk),Finset.mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_le hq),hb⟩,mem_univ _⟩⟩
  have integer (N : ℕ) : |3*((F N).card:ℝ)-4*(N:ℝ)^3| ≤ 32*((N:ℝ)+1)^2 := by
    have h := NullConeRadiative.spherical_mode_count_cubic_remainder N
    simpa only [F,A,card_sigma,card_univ,Fintype.card_prod,Fintype.card_fin,sum_filter,
      Nat.mul_comm 2] using h
  let S := fun x : ℝ => (F ⌈x⌉₊).filter (fun i => ω i ≤ x)
  have sm (x : ℝ) (i : Mode) : i ∈ S x ↔ ω i ≤ x := by
    simp only [S,mem_filter,mem]
    exact ⟨And.right,fun h => ⟨h.trans (Nat.le_ceil x),h⟩⟩
  refine ⟨S,sm,?_⟩
  intro x hx
  let n := ⌊x⌋₊
  let m := ⌈x⌉₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le hx
  have hn' : x ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hm : (m:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx).le
  have lo : ((F n).card:ℝ) ≤ (S x).card := by
    exact_mod_cast card_le_card (fun i hi => (sm x i).mpr (((mem n i).mp hi).trans hn))
  have hi : ((S x).card:ℝ) ≤ (F m).card := by exact_mod_cast card_le_card (filter_subset _ _)
  have nl := (abs_le.mp (integer n)).1
  have mu := (abs_le.mp (integer m)).2
  have n2 : ((n:ℝ)+1)^2 ≤ (x+1)^2 := by gcongr
  have n3 : x^3 ≤ ((n:ℝ)+1)^3 := by gcongr
  have m2 : ((m:ℝ)+1)^2 ≤ (x+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have m3 : (m:ℝ)^3 ≤ (x+1)^3 := by gcongr
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]
