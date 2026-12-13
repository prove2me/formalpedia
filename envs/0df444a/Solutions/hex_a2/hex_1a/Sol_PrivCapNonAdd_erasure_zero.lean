-- Prove2me | solution 1 for PrivCapNonAdd.erasure_zero
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T17:36:19.35852+00:00
-- url     : https://prove2.me/submissions/a7acb768-ebc4-4719-aeae-fbb43bd1d308

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private def flipFin2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma flipFin2_involutive (i : Fin 2) : flipFin2 (flipFin2 i) = i := by
  fin_cases i <;> rfl

private def erasureEquiv (c : Type) : (c × Fin 2) ≃ (Fin 2 × c) where
  toFun p := (flipFin2 p.2, p.1)
  invFun q := (q.2, flipFin2 q.1)
  left_inv p := by simp [flipFin2_involutive]
  right_inv q := by simp [flipFin2_involutive]

private lemma erasureIso_swap (c : Type) [Fintype c] [DecidableEq c] (c₀ : c)
    (p1 : c × Fin 2) (p2 : Fin 2 × c) (x : c) :
    erasureIso c c₀ (p1, p2) x =
      erasureIso c c₀ ((erasureEquiv c).symm p2, erasureEquiv c p1) x := by
  rcases p1 with ⟨x', f1⟩
  rcases p2 with ⟨f2, y'⟩
  fin_cases f1 <;> fin_cases f2 <;>
    simp [erasureIso, erasureEquiv, flipFin2, add_comm, and_comm]

private lemma erasure_pow_out_eq_submatrix (c : Type) [Fintype c] [DecidableEq c] (c₀ : c)
    (n : ℕ) (ω : ((erasure c c₀).pow n).Ω) (ρ : Matrix (Fin n → c) (Fin n → c) ℂ) :
    ((erasure c c₀).pow n).out ω ρ =
      (((erasure c c₀).pow n).comp ω ρ).submatrix
        (Equiv.piCongrRight fun _ => erasureEquiv c)
        (Equiv.piCongrRight fun _ => erasureEquiv c) := by
  let E := Equiv.piCongrRight fun _ : Fin n => erasureEquiv c
  ext i j
  change ∑ k : Fin n → Fin 2 × c,
      ((isoPi fun _ : Fin n => erasureIso c c₀) * ρ *
        (isoPi fun _ : Fin n => erasureIso c c₀)ᴴ) (i, k) (j, k) =
    ∑ k' : Fin n → c × Fin 2,
      ((isoPi fun _ : Fin n => erasureIso c c₀) * ρ *
        (isoPi fun _ : Fin n => erasureIso c c₀)ᴴ) (k', E i) (k', E j)
  refine (Equiv.sum_comp E (fun k : Fin n → Fin 2 × c =>
    ((isoPi fun _ : Fin n => erasureIso c c₀) * ρ *
      (isoPi fun _ : Fin n => erasureIso c c₀)ᴴ) (i, k) (j, k))).symm.trans ?_
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    have h := erasureIso_swap c c₀ (i m) (E k' m) (x m)
    simpa [E] using h
  · congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    have h := erasureIso_swap c c₀ (j m) (E k' m) (y m)
    simpa [E] using h

private lemma erasure_pow_entropy_eq (c : Type) [Fintype c] [DecidableEq c] (c₀ : c)
    (n : ℕ) (ω : ((erasure c c₀).pow n).Ω) (ρ : Matrix (Fin n → c) (Fin n → c) ℂ) :
    entropy (((erasure c c₀).pow n).out ω ρ) = entropy (((erasure c c₀).pow n).comp ω ρ) := by
  rw [erasure_pow_out_eq_submatrix]
  exact entropy_submatrix _ _

private lemma exists_density {α : Type} [Fintype α] [DecidableEq α] (a₀ : α) :
    ∃ ρ : Matrix α α ℂ, IsDensity ρ := by
  let v : α → ℂ := fun x => if x = a₀ then 1 else 0
  refine ⟨vecMulVec v (star v), ?_, ?_⟩
  · exact Matrix.posSemidef_vecMulVec_self_star v
  · simp [Matrix.trace, Matrix.diag, vecMulVec, v]

theorem solution (c : Type) [Fintype c] [DecidableEq c] (c₀ : c) :
    (erasure c c₀).capP = 0 ∧ (erasure c c₀).capQ = 0 := by
  have hP1 : ∀ n : ℕ, ((erasure c c₀).pow n).P1 = 0 := fun n => by
    unfold LChannel.P1
    have hset : {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
        (ρ : Fin m → Matrix (Fin n → c) (Fin n → c) ℂ),
        IsEnsemble p ρ ∧ v = ((erasure c c₀).pow n).holevo p ρ -
          ((erasure c c₀).pow n).holevoComp p ρ} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, p, ρ, _, rfl⟩
        have hEq : ((erasure c c₀).pow n).holevo p ρ =
            ((erasure c c₀).pow n).holevoComp p ρ := by
          unfold LChannel.holevo LChannel.holevoComp
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          unfold holevoOp
          simp only [erasure_pow_entropy_eq]
        linarith
      · rintro rfl
        obtain ⟨ρ₀, hρ₀⟩ := exists_density (fun _ : Fin n => c₀)
        refine ⟨1, fun _ => 1, fun _ => ρ₀, ⟨fun _ => zero_le_one, by simp, fun _ => hρ₀⟩, ?_⟩
        have hEq : ((erasure c c₀).pow n).holevo (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ρ₀) =
            ((erasure c c₀).pow n).holevoComp (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ρ₀) := by
          unfold LChannel.holevo LChannel.holevoComp
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          unfold holevoOp
          simp only [erasure_pow_entropy_eq]
        linarith
    rw [hset, csSup_singleton]
  have hQ1 : ∀ n : ℕ, ((erasure c c₀).pow n).Q1 = 0 := fun n => by
    unfold LChannel.Q1
    have hset : {v : ℝ | ∃ ρ : Matrix (Fin n → c) (Fin n → c) ℂ,
        IsDensity ρ ∧ v = ((erasure c c₀).pow n).cohInfo ρ} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ρ, _, rfl⟩
        unfold LChannel.cohInfo
        simp only [erasure_pow_entropy_eq, sub_self, integral_zero]
      · rintro rfl
        obtain ⟨ρ₀, hρ₀⟩ := exists_density (fun _ : Fin n => c₀)
        refine ⟨ρ₀, hρ₀, ?_⟩
        unfold LChannel.cohInfo
        simp only [erasure_pow_entropy_eq, sub_self, integral_zero]
    rw [hset, csSup_singleton]
  constructor
  · unfold LChannel.capP
    have hset : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = ((erasure c c₀).pow n).P1 / n} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP1, zero_div]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, le_rfl, h⟩⟩
    rw [hset, csSup_singleton]
  · unfold LChannel.capQ
    have hset : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = ((erasure c c₀).pow n).Q1 / n} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hQ1, zero_div]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, le_rfl, h⟩⟩
    rw [hset, csSup_singleton]
