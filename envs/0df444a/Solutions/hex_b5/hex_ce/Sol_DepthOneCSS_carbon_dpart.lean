-- Prove2me | solution 1 for DepthOneCSS.carbon_dpart
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:42:28.511002+00:00
-- url     : https://prove2.me/submissions/047e002e-b6f4-4776-8973-1ed0061f176a

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon
import Theorems.hex_7d.hex_19.Thm_DepthOneCSS_carbon_coupled
import Theorems.hex_33.hex_bd.Thm_DepthOneCSS_eq_a5

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace CarbonDpartAux

/-- Membership in `perp` of a span is orthogonality to the spanning set. -/
lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]

/-- The Z support `{1, 3, 11, 12}` commutes with every X check of the Carbon code. -/
lemma zlog_perp : lab [1, 3, 11, 12] ∈ perp carbon.SX := by
  show lab [1, 3, 11, 12] ∈ perp (Submodule.span (ZMod 2) {v | v ∈ _})
  rw [mem_perp_span]
  intro y hy
  simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The X support `{1, 2, 5, 8}` (the logical `X̄₁` of the frozen cube) commutes with every Z
check of the Carbon code. -/
lemma xlog_perp : lab [1, 2, 5, 8] ∈ perp carbon.SZ := by
  show lab [1, 2, 5, 8] ∈ perp (Submodule.span (ZMod 2) {v | v ∈ _})
  rw [mem_perp_span]
  intro y hy
  simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide

lemma pair_odd : (lab [1, 3, 11, 12] : BVec (Fin 12)) ⬝ᵥ lab [1, 2, 5, 8] = 1 := by
  decide

lemma zlog_nontrivial : carbon.IsNontrivialLogical 0 (lab [1, 3, 11, 12]) := by
  refine ⟨Submodule.zero_mem _, zlog_perp, ?_⟩
  rintro ⟨_, hZ⟩
  have h := xlog_perp (lab [1, 3, 11, 12]) hZ
  have h' : (lab [1, 3, 11, 12] : BVec (Fin 12)) ⬝ᵥ lab [1, 2, 5, 8] = 0 := h
  rw [pair_odd] at h'
  exact one_ne_zero h'

lemma zlog_parts :
    CSSCode.partsMet carbonTriangle (pauliSupp 0 (lab [1, 3, 11, 12] : BVec (Fin 12))) = 2 := by
  unfold CSSCode.partsMet pauliSupp carbonTriangle lab
  decide

lemma triangle_fibres : ∀ b : Fin 4, (univ.filter fun i => carbonTriangle i = b).card ≤ 3 := by
  unfold carbonTriangle
  decide

lemma carbon_dist_eq : carbon.dist = 4 := by
  obtain ⟨-, -, -, -, -, -, -, hX, hZ, -, -⟩ := carbon_coupled
  rw [CSSCode.dist, hX, hZ, min_self]

lemma carbon_valid : carbon.IsValid := carbon_coupled.2.2.2.2.2.2.2.2.2.1

lemma partDist_le : carbon.partDist carbonTriangle ≤ 2 := by
  have h : carbon.partDist carbonTriangle ≤
      (CSSCode.partsMet carbonTriangle (pauliSupp 0 (lab [1, 3, 11, 12] : BVec (Fin 12))) : ℕ∞) :=
    iInf₂_le ((0 : BVec (Fin 12)), lab [1, 3, 11, 12]) zlog_nontrivial
  rw [zlog_parts] at h
  exact_mod_cast h

lemma partDist_ge : 2 ≤ carbon.partDist carbonTriangle := by
  have h := (eq_a5 carbon carbon_valid carbonTriangle 3 (by norm_num) triangle_fibres).1
  rw [carbon_dist_eq] at h
  generalize carbon.partDist carbonTriangle = d at h ⊢
  induction d using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have h4 : ((4 : ℕ) : ℕ∞) ≤ ((3 * n : ℕ) : ℕ∞) := by
      push_cast
      exact h
    have : (4 : ℕ) ≤ 3 * n := by exact_mod_cast h4
    exact_mod_cast (by omega : 2 ≤ n)

end CarbonDpartAux

open CarbonDpartAux in
/-- Carbon triangle-layer partition distance (Sec. IV C, p. 7): the triangle layer of the Carbon
code has `d_part = 2`. The logical operator `Z1 Z3 Z11 Z12` is supported on the two triangles
`{1,2,12}` and `{3,4,11}`, and `⌈d/3⌉ = 2` with `d = 4` is a lower bound. -/
theorem solution :
    carbon.partDist carbonTriangle = 2 ∧
    carbon.IsNontrivialLogical 0 (lab [1, 3, 11, 12]) ∧
    CSSCode.partsMet carbonTriangle (pauliSupp 0 (lab [1, 3, 11, 12] : BVec (Fin 12))) = 2 ∧
    carbon.dist = 4 :=
  ⟨le_antisymm partDist_le partDist_ge, zlog_nontrivial, zlog_parts, carbon_dist_eq⟩
