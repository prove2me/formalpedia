-- Prove2me | solution 1 for CodedSorting.partial_swaps_16_17
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:27:40.893261+00:00
-- url     : https://prove2.me/submissions/69402f55-2086-4eaa-a796-94b05683dff1

import Mathlib
import Definitions.hex_c1.hex_73.Def_CodedSorting_LinAlg

open CodedSorting
open Matrix

namespace P2M_8bca0b29

lemma psw_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ) :
    psw A * psw B = psw (A + B - (A * B + A * B)) := by
  unfold psw
  rw [fromBlocks_multiply]
  congr 1 <;> noncomm_ring

lemma psw_zero {m : ℕ} : psw (0 : Matrix (Fin m) (Fin m) ℚ) = 1 := by
  unfold psw
  simp [fromBlocks_one]

lemma psw_one {m : ℕ} : psw (1 : Matrix (Fin m) (Fin m) ℚ) = Matrix.fromBlocks 0 1 1 0 := by
  unfold psw
  simp

lemma orth_mul {m : ℕ} (U V : Submodule ℚ (Fin m → ℚ)) (P Q : Matrix (Fin m) (Fin m) ℚ)
    (hP : IsOrthProj U P) (hQ : IsOrthProj V Q) (hUV : U ≤ V) : Q * P = P := by
  obtain ⟨hPt, hPP, hPr⟩ := hP
  obtain ⟨hQt, hQQ, hQr⟩ := hQ
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  refine LinearMap.ext fun x => ?_
  have hx : Matrix.toLin' P x ∈ LinearMap.range (Matrix.toLin' Q) := by
    rw [hQr]; apply hUV; rw [← hPr]; exact LinearMap.mem_range_self _ x
  obtain ⟨y, hy⟩ := hx
  rw [LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hQQ]

lemma part5 {m : ℕ} : ∀ (r : ℕ) (Ps : Fin r → Matrix (Fin m) (Fin m) ℚ),
    (∀ k l, k ≠ l → Ps k * Ps l = 0) →
      psw (∑ k, Ps k) = (List.ofFn (fun k => psw (Ps k))).prod := by
  intro r
  induction r with
  | zero => intro Ps _; simp [psw_zero]
  | succ r ih =>
    intro Ps h
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    rw [← ih (fun k => Ps k.succ) (fun k l hkl => h _ _ (fun e => hkl (Fin.succ_injective _ e)))]
    rw [psw_mul]
    have : Ps 0 * ∑ k : Fin r, Ps k.succ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (fun k _ => h _ _ (Fin.succ_ne_zero k).symm)
    rw [this]
    simp


section Generic
variable {N : ℕ} (ξ : Fin N → ℚ) (i j : Fin N)

lemma lowerL_lower (hij : i < j) (hzi : ∀ k, k < i → ξ k = 0) :
    ∀ a b, a < b → lowerL ξ i j a b = 0 := by
  intro a b hab
  simp only [lowerL]
  by_cases h1 : b = i
  · subst h1
    have ha : a ≠ j := ne_of_lt (lt_trans hab hij)
    simp [hzi a hab, ha]
  · by_cases h2 : b = j
    · subst h2
      simp [h1, ne_of_lt hab]
    · by_cases h3 : i < b ∧ b < j
      · simp [h1, h2, h3, ne_of_lt hab, ne_of_lt (lt_trans hab h3.2)]
      · simp [h1, h2, h3, ne_of_lt hab]

lemma dot_ne (hi : ξ i ≠ 0) : ξ ⬝ᵥ ξ ≠ 0 := by
  intro h
  rw [dotProduct_self_eq_zero] at h
  exact hi (by rw [h]; rfl)

lemma lowerL_diag (hij : i < j) (hi : ξ i ≠ 0) (hj : ξ j ≠ 0) :
    ∀ a, lowerL ξ i j a a ≠ 0 := by
  have hν := dot_ne ξ i hi
  intro a
  simp only [lowerL]
  by_cases h1 : a = i
  · subst h1
    simp [hij.ne, hi]
  · by_cases h2 : a = j
    · subst h2
      simp [h1, hν, hj]
    · by_cases h3 : i < a ∧ a < j
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

lemma vecMul_lowerL (hij : i < j) (hi : ξ i ≠ 0) (hj : ξ j ≠ 0) (hzi : ∀ k, k < i → ξ k = 0)
    (hzj : ∀ k, j < k → ξ k = 0) :
    ξ ᵥ* lowerL ξ i j = fun b => if b = i then (ξ ⬝ᵥ ξ) / 2
      else if b = j then -(ξ ⬝ᵥ ξ) / 2 else 0 := by
  have hν := dot_ne ξ i hi
  ext b
  simp only [vecMul, dotProduct, lowerL]
  by_cases h1 : b = i
  · subst h1
    simp only [if_true, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ]
    field_simp
    ring
  · by_cases h2 : b = j
    · subst h2
      simp only [h1, if_false, if_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      field_simp
    · by_cases h3 : i < b ∧ b < j
      · simp only [h1, h2, h3, if_false, if_true, and_self, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        field_simp
        ring
      · simp only [h1, h2, h3, if_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
        rcases lt_or_gt_of_ne h1 with h | h
        · exact hzi b h
        · have : j < b := by
            rcases lt_or_gt_of_ne h2 with h' | h'
            · exact absurd ⟨h, h'⟩ h3
            · exact h'
          exact hzj b this

lemma householder (hij : i < j) (hi : ξ i ≠ 0) (hj : ξ j ≠ 0) (hzi : ∀ k, k < i → ξ k = 0)
    (hzj : ∀ k, j < k → ξ k = 0) :
    (1 - (2 / (ξ ⬝ᵥ ξ)) • vecMulVec ξ ξ) * lowerL ξ i j =
      lowerL ξ i j * (Equiv.swap i j).permMatrix ℚ := by
  have hν := dot_ne ξ i hi
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul,
    vecMul_lowerL ξ i j hij hi hj hzi hzj, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_swap]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.submatrix_apply, id,
    smul_eq_mul]
  by_cases h1 : b = i
  · subst h1
    simp only [if_true, if_false, Equiv.swap_apply_left, lowerL, hij.ne']
    field_simp
    split_ifs <;> ring
  · by_cases h2 : b = j
    · subst h2
      simp only [h1, if_false, if_true, Equiv.swap_apply_right, lowerL]
      field_simp
      split_ifs <;> ring
    · simp only [h1, h2, if_false, mul_zero, sub_zero, Equiv.swap_apply_of_ne_of_ne h1 h2]

end Generic

lemma part6 {m : ℕ} (u : Fin m → ℚ) (i j : Fin (m + m)) (hu : u ≠ 0)
    (hi : Fin.append u (-u) i ≠ 0) (hzi : ∀ k, k < i → Fin.append u (-u) k = 0)
    (hj : Fin.append u (-u) j ≠ 0) (hzj : ∀ k, j < k → Fin.append u (-u) k = 0) :
      (i : ℕ) < m ∧ m ≤ (j : ℕ) ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) =
        1 - (2 / (Fin.append u (-u) ⬝ᵥ Fin.append u (-u))) •
          vecMulVec (Fin.append u (-u)) (Fin.append u (-u)) ∧
      (∀ a b, a < b → lowerL (Fin.append u (-u)) i j a b = 0) ∧
      (∀ a, lowerL (Fin.append u (-u)) i j a a ≠ 0) ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) * lowerL (Fin.append u (-u)) i j =
        lowerL (Fin.append u (-u)) i j * (Equiv.swap i j).permMatrix ℚ ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) =
        lowerL (Fin.append u (-u)) i j * (Equiv.swap i j).permMatrix ℚ *
          (lowerL (Fin.append u (-u)) i j)⁻¹ := by
  obtain ⟨k0, hk0⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have him : (i : ℕ) < m := by
    by_contra h
    push Not at h
    have hlt : Fin.castAdd m k0 < i := by
      rw [Fin.lt_def]; simp; omega
    have := hzi _ hlt
    rw [Fin.append_left] at this
    exact hk0 this
  have hjm : m ≤ (j : ℕ) := by
    by_contra h
    push Not at h
    have hlt : j < Fin.natAdd m k0 := by
      rw [Fin.lt_def]; simp; omega
    have := hzj _ hlt
    rw [Fin.append_right] at this
    exact hk0 (neg_eq_zero.mp this)
  have hij : i < j := by rw [Fin.lt_def]; omega
  have huu : u ⬝ᵥ u ≠ 0 := by
    intro h; rw [dotProduct_self_eq_zero] at h; exact hu h
  have hν : Fin.append u (-u) ⬝ᵥ Fin.append u (-u) = 2 * (u ⬝ᵥ u) := by
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply,
      neg_mul_neg]
    ring
  have hD : pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) =
        1 - (2 / (Fin.append u (-u) ⬝ᵥ Fin.append u (-u))) •
          vecMulVec (Fin.append u (-u)) (Fin.append u (-u)) := by
    rw [hν]
    have hc : (2 : ℚ) / (2 * (u ⬝ᵥ u)) = (u ⬝ᵥ u)⁻¹ := by field_simp
    rw [hc]
    have hne : ∀ a b : Fin m, Fin.castAdd m a ≠ Fin.natAdd m b := by
      intro a b h
      have := congrArg Fin.val h
      simp at this
      omega
    have hne' : ∀ a b : Fin m, Fin.natAdd m a ≠ Fin.castAdd m b := fun a b h => hne b a h.symm
    ext a b
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
    simp only [pswFlat, psw, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Fin.append_left, Fin.append_right, Matrix.one_apply, smul_eq_mul, Pi.neg_apply,
      Fin.castAdd_inj, Fin.natAdd_inj, hne, hne', if_false] <;>
    ring
  have hlow := lowerL_lower _ i j hij hzi
  have hdiag := lowerL_diag _ i j hij hi hj
  have hDL : pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) * lowerL (Fin.append u (-u)) i j =
        lowerL (Fin.append u (-u)) i j * (Equiv.swap i j).permMatrix ℚ := by
    rw [hD]; exact householder _ i j hij hi hj hzi hzj
  refine ⟨him, hjm, hD, hlow, hdiag, hDL, ?_⟩
  have hdet : IsUnit (lowerL (Fin.append u (-u)) i j).det := by
    rw [Matrix.det_of_isLowerTriangular _
      (fun a b h => hlow a b (OrderDual.toDual_lt_toDual.mp h))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hdiag a)
  calc pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u)
      = pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) *
          (lowerL (Fin.append u (-u)) i j * (lowerL (Fin.append u (-u)) i j)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hDL]

end P2M_8bca0b29

open P2M_8bca0b29 in
theorem solution (m : ℕ) :
    (∀ P : Matrix (Fin m) (Fin m) ℚ, P * P = P → psw P * psw P = 1) ∧
    psw (0 : Matrix (Fin m) (Fin m) ℚ) = 1 ∧
    psw (1 : Matrix (Fin m) (Fin m) ℚ) = Matrix.fromBlocks 0 1 1 0 ∧
    (∀ (U V : Submodule ℚ (Fin m → ℚ)) (P Q : Matrix (Fin m) (Fin m) ℚ),
      IsOrthProj U P → IsOrthProj V Q → U ≤ V →
        P * Q = P ∧ Q * P = P ∧ psw Q * psw P = psw (Q - P) ∧ psw P * psw Q = psw (Q - P)) ∧
    (∀ (r : ℕ) (Ps : Fin r → Matrix (Fin m) (Fin m) ℚ), (∀ k l, k ≠ l → Ps k * Ps l = 0) →
      psw (∑ k, Ps k) = (List.ofFn (fun k => psw (Ps k))).prod) ∧
    (∀ (u : Fin m → ℚ) (i j : Fin (m + m)), u ≠ 0 →
      Fin.append u (-u) i ≠ 0 → (∀ k, k < i → Fin.append u (-u) k = 0) →
      Fin.append u (-u) j ≠ 0 → (∀ k, j < k → Fin.append u (-u) k = 0) →
      (i : ℕ) < m ∧ m ≤ (j : ℕ) ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) =
        1 - (2 / (Fin.append u (-u) ⬝ᵥ Fin.append u (-u))) •
          vecMulVec (Fin.append u (-u)) (Fin.append u (-u)) ∧
      (∀ a b, a < b → lowerL (Fin.append u (-u)) i j a b = 0) ∧
      (∀ a, lowerL (Fin.append u (-u)) i j a a ≠ 0) ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) * lowerL (Fin.append u (-u)) i j =
        lowerL (Fin.append u (-u)) i j * (Equiv.swap i j).permMatrix ℚ ∧
      pswFlat ((u ⬝ᵥ u)⁻¹ • vecMulVec u u) =
        lowerL (Fin.append u (-u)) i j * (Equiv.swap i j).permMatrix ℚ *
          (lowerL (Fin.append u (-u)) i j)⁻¹) := by
  refine ⟨?_, psw_zero, psw_one, ?_, part5, ?_⟩
  · intro P hP
    rw [psw_mul, hP]
    simp [psw_zero]
  · intro U V P Q hP hQ hUV
    have h1 : Q * P = P := orth_mul U V P Q hP hQ hUV
    have h2 : P * Q = P := by
      have := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, hP.1, hQ.1] at this
      exact this
    refine ⟨h2, h1, ?_, ?_⟩
    · rw [psw_mul, h1]; congr 1; abel
    · rw [psw_mul, h2]; congr 1; abel
  · intro u i j hu hi hzi hj hzj
    exact part6 u i j hu hi hzi hj hzj
