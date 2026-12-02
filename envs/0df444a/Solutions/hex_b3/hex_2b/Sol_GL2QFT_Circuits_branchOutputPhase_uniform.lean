-- Prove2me | solution 1 for GL2QFT.Circuits.branchOutputPhase_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T09:00:51.168606+00:00
-- url     : https://prove2.me/submissions/6fbe4fcc-b5ec-4c7c-8b08-ee297f5ddac6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_45.hex_33.Thm_GL2QFT_Circuits_fieldCharacterPair_uniform
import Theorems.hex_75.hex_fd.Thm_GL2QFT_Circuits_branchOutputOperands_uniform
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchOutputOperands QAlgorithms
open GL2QFT.Supplement.AGammaGates

namespace BranchOutputReduction

private lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  have h : ∃ n : ℕ, D.gen ^ n = 1 := ⟨0, pow_zero _⟩
  simp only [FieldData.dlog, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero _))

private lemma dlog2_one (D : FieldData) : D.dlog2 1 = 0 := by
  have h : ∃ n : ℕ, D.h ^ n = 1 := ⟨0, pow_zero _⟩
  simp only [FieldData.dlog2, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero _))

private lemma chi_one (D : FieldData) (γ : D.Lab) : D.chi γ 1 = 1 := by
  simp [FieldData.chi, dlog_one]

private lemma theta_one (D : FieldData) (γ : D.Lab2) : D.theta γ 1 = 1 := by
  simp [FieldData.theta, dlog2_one]

private lemma unitOrOne_val {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    (unitOrOne x : K) = x := by simp [unitOrOne, hx]

private lemma splitScalar_ne_zero (D : FieldData) (b : BranchSrc D) : splitScalar D b ≠ 0 := by
  rcases b with ⟨⟨tag, r⟩, h⟩
  unfold splitScalar
  split
  · exact one_ne_zero
  next hr =>
    split
    · exact one_ne_zero
    next ht =>
      have htag : tag = false := Bool.eq_false_iff.mpr ht
      change (tag = false ∧ ∃ a : D.Fq, a ≠ 0 ∧ r = algebraMap D.Fq D.Fq2 a) ∨
        (tag = true ∧ r ≠ 0 ∧ r ^ (D.q + 1) = 1) at h
      rcases h with ⟨_, a, _, rfl⟩ | ⟨htag', _, _⟩
      · rw [branchRatio_coeff_base]
        apply inv_ne_zero
        intro he
        have ha : a = -1 := by linear_combination he
        exact hr (Or.inr (by simp [ha]))
      · simp_all

private lemma nonsplitScalar_ne_zero (D : FieldData) (b : BranchSrc D) : nonsplitScalar D b ≠ 0 := by
  rcases b with ⟨⟨tag, r⟩, h⟩
  unfold nonsplitScalar
  split
  · exact one_ne_zero
  next hr =>
    split
    next ht =>
      have htag : tag = true := ht
      change (tag = false ∧ ∃ a : D.Fq, a ≠ 0 ∧ r = algebraMap D.Fq D.Fq2 a) ∨
        (tag = true ∧ r ≠ 0 ∧ r ^ (D.q + 1) = 1) at h
      have h0 : r ≠ 0 := by rcases h with h | h <;> simp_all
      apply div_ne_zero h0
      intro he
      exact hr (Or.inr (by linear_combination he))
    · exact one_ne_zero

private lemma phase_entry (D : FieldData) (x : D.Lab × BranchSrc D) :
    charPhase D (view D x).2 = branchOutputPhase D x := by
  unfold charPhase view
  dsimp only
  rw [unitOrOne_val _ (splitScalar_ne_zero D x.2),
    unitOrOne_val _ (nonsplitScalar_ne_zero D x.2)]
  rcases x with ⟨γ, ⟨⟨tag, r⟩, h⟩⟩
  simp only [splitScalar, nonsplitScalar, branchOutputPhase]
  split_ifs <;> simp [chi_one, theta_one]

private lemma view_inj (D : FieldData) : Function.Injective (view D) :=
  fun _ _ h => congrArg Prod.fst h

private lemma phase_on_operands :
    UniformlyImplementsOn (fun D => 2 < D.q) code code
      (fun D => Matrix.diagonal (branchOutputPhase D)) := by
  have hf := uniformlyImplementsOn_frame gammaFq2BranchCode fieldCharacterPair_uniform
    branchOutputOperands_uniform.1 branchOutputOperands_uniform.2.1
  have hr := uniformlyImplementsOn_restrict view view hf
    (fun D _ => view_inj D) (fun D _ => view_inj D) (by
      intro D _ x y hy
      have hne : y ≠ view D x := Ne.symm (hy x)
      by_cases hfst : y.1 = (view D x).1
      · have hsnd : y.2 ≠ (view D x).2 := fun e => hne (Prod.ext hfst e)
        simp [frameMat, hfst, Matrix.diagonal_apply_ne _ hsnd]
      · simp [frameMat, hfst])
  apply uniformlyImplementsOn_eq hr
  intro D _
  ext y x
  change frameMat (Matrix.diagonal (charPhase D)) (view D y) (view D x) = _
  by_cases he : y = x
  · subst y
    simp only [frameMat, Matrix.of_apply, if_true, Matrix.diagonal_apply_eq]
    exact phase_entry D x
  · have hfst : (view D y).1 ≠ (view D x).1 := he
    simp [frameMat, hfst, Matrix.diagonal_apply_ne _ he]

private lemma norm_action_of_iso {X : Type} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]

private lemma phase_iso (D : FieldData) :
    (Matrix.diagonal (branchOutputPhase D)).conjTranspose * Matrix.diagonal (branchOutputPhase D) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  change star (branchOutputPhase D x) * branchOutputPhase D x = 1
  rw [Complex.star_def, Complex.conj_mul']
  simp [branchOutputPhase_norm]

end BranchOutputReduction

open BranchOutputReduction

theorem solution :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => gammaFq2BranchCode D) (fun D => gammaFq2BranchCode D)
      (fun D => Matrix.diagonal (branchOutputPhase D)) := by
  have prepare := branchOutputOperands_uniform.2.2
  have unprepare := uniformlyImplementsOn_adjoint prepare (by
    intro D _
    constructor <;> simp <;> ext i j <;> simp [Matrix.one_apply])
  have forward := uniformlyImplementsOn_seq prepare phase_on_operands (by intro D _ ψ; simp)
  have phased := uniformlyImplementsOn_eq forward (fun D _ => Matrix.mul_one _)
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq phased unprepare
    (fun D _ => norm_action_of_iso _ (phase_iso D)))
  intro D _
  simp
