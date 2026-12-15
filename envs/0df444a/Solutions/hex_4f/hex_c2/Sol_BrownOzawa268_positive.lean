-- Prove2me | solution 1 for BrownOzawa268.positive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.138939+00:00
-- url     : https://prove2.me/submissions/e7c8c56b-8442-47a0-9bcc-1eabd68ba5fd

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268

section
noncomputable section
namespace BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

@[simp] lemma mem_tr (x g : G) (F : Finset G) :
    x ∈ tr g F ↔ g⁻¹ * x ∈ F := mem_map_equiv

lemma translate_card (F : Finset G) (a b : G) :
    (F ∩ tr (a⁻¹ * b) F).card = (tr a F ∩ tr b F).card := by
  rw [← card_map (s := F ∩ tr (a⁻¹ * b) F) (Equiv.mulLeft a).toEmbedding, map_inter]
  have e : tr a (tr (a⁻¹ * b) F) = tr b F := by
    ext x
    simp [mul_assoc]
  exact congrArg Finset.card (congrArg (fun t => tr a F ∩ t) e)

end BrownOzawa268

end

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]
theorem solution (F : Finset G) : PositiveDefinite (overlap F) := by
  intro n g
  let S := univ.biUnion (fun i => tr (g i) F)
  let V : Matrix (↥S) (Fin n) ℂ := Matrix.of fun x i => if x.val ∈ tr (g i) F then 1 else 0
  have gram (i j : Fin n) : (Vᴴ * V) i j = ((tr (g i) F ∩ tr (g j) F).card : ℂ) := by
    let T := tr (g i) F ∩ tr (g j) F
    have sub : T ⊆ S := fun x hx => mem_biUnion.mpr
      ⟨i, mem_univ _, (mem_inter.mp hx).1⟩
    have e : S.filter (· ∈ T) = T := by rw [filter_mem_eq_inter, inter_eq_right.mpr sub]
    calc
      _ = ∑ x ∈ S, if x ∈ T then (1 : ℂ) else 0 := by
        rw [Matrix.mul_apply, sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
        apply sum_congr rfl
        intro x _
        by_cases hi : x.val ∈ tr (g i) F <;> by_cases hj : x.val ∈ tr (g j) F <;>
          simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, T, mem_inter, hi, hj] <;> simp
      _ = _ := by rw [sum_boole, e]
  have pos := (Matrix.posSemidef_conjTranspose_mul_self V).smul
    (show (0 : ℝ) ≤ (F.card : ℝ)⁻¹ by positivity)
  convert pos using 1
  ext i j : 1
  simp only [Matrix.of_apply, Matrix.smul_apply, gram, overlap, translate_card,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
