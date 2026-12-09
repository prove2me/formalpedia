-- Prove2me | solution 1 for HKOT23.FiniteSampler.givens_first_column
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:17:48.583381+00:00
-- url     : https://prove2.me/submissions/59088739-9d38-4e01-ac86-bbd4d87c9aa9

import Mathlib
import Theorems.hex_98.hex_8a.Thm_HKOT23_FiniteSampler_two_level_givens_action
import Theorems.hex_03.hex_f1.Thm_HKOT23_FiniteSampler_givens_sweep_in_subgroup

set_option autoImplicit false
set_option linter.all false

open Matrix HKOT23.FiniteSampler

theorem solution (n : ℕ) (H : Subgroup (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ))
    (hH : ∀ (e : Fin 2 ⊕ Fin n ≃ Fin (2+n))
      (D : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ U : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ,
        U.val = Matrix.reindex e e (Matrix.fromBlocks D.val 0 0 1) → U ∈ H)
    (U : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ) :
    ∃ V ∈ H, ∀ i, (V*U).val i 0 = if i=0 then 1 else 0 := by
  let e₀ : Fin 2 ⊕ Fin n ≃ Fin (2+n) := finSumFinEquiv
  have he₀ : e₀ (Sum.inl 0) = 0 := by
    apply Fin.ext
    rfl
  have he₁ : e₀ (Sum.inl 1) ≠ 0 := fun h =>
    Sum.inl.inj (e₀.injective (h.trans he₀.symm)) |> (by decide : (1:Fin 2) ≠ 0)
  have rotations (j : Fin (2+n)) (hj : j ≠ 0) (v : Fin (2+n) → ℂ) :
      ∃ U' : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ, U' ∈ H ∧
        (U'.val *ᵥ v) j = 0 ∧
        (∃ r : ℝ, 0 ≤ r ∧ (U'.val *ᵥ v) 0 = r) ∧
        ∀ k, k ≠ 0 → k ≠ j → (U'.val *ᵥ v) k = v k := by
    let e := e₀.trans (Equiv.swap (e₀ (Sum.inl 1)) j)
    have h₀ : e (Sum.inl 0) = 0 := by
      change Equiv.swap (e₀ (Sum.inl 1)) j (e₀ (Sum.inl 0)) = 0
      rw [he₀,Equiv.swap_apply_of_ne_of_ne he₁.symm hj.symm]
    have h₁ : e (Sum.inl 1) = j := by simp [e]
    obtain ⟨D,hU',hf,hs,hk⟩ := two_level_givens_action n e v
    let U' : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ :=
      ⟨Matrix.reindex e e (Matrix.fromBlocks D.val 0 0 1),hU'⟩
    refine ⟨U',hH e D U' rfl,by rw [← h₁]; exact hs,?_,?_⟩
    · exact ⟨_,Real.sqrt_nonneg _,by rw [← h₀]; exact hf⟩
    · intro k hk₀ hk₁
      obtain ⟨x,rfl⟩ := e.surjective k
      rcases x with i|i
      · fin_cases i
        · exact False.elim (hk₀ h₀)
        · exact False.elim (hk₁ h₁)
      · exact hk i
  obtain ⟨V,hV,hZ,hR⟩ := givens_sweep_in_subgroup H 0 rotations (fun i => U.val i 0)
  let A := (V*U).val
  have hAct (i : Fin (2+n)) : A i 0 = (V.val *ᵥ (fun i => U.val i 0)) i := rfl
  obtain ⟨r,hr,h0⟩ := hR ⟨e₀ (Sum.inl 1),he₁⟩
  have ha0 : A 0 0 = (r:ℂ) := (hAct 0).trans h0
  have hz (i : Fin (2+n)) (hi : i ≠ 0) : A i 0 = 0 := (hAct i).trans (hZ i hi)
  have hUnit : A ∈ Matrix.unitaryGroup (Fin (2+n)) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (V*U).property).1
  have hNorm := congrArg (fun M : Matrix (Fin (2+n)) (Fin (2+n)) ℂ => M 0 0)
      ((Unitary.mem_iff.mp hUnit).1 : Aᴴ * A = 1)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_pos rfl] at hNorm
  rw [Finset.sum_eq_single (0 : Fin (2+n))] at hNorm
  · change star (A 0 0) * A 0 0 = (1:ℂ) at hNorm
    have Hrr : (r:ℂ)*(r:ℂ) = 1 := by simpa [ha0] using hNorm
    have Hr : r*r = 1 := by exact_mod_cast Hrr
    have hr1 : r=1 := by nlinarith
    refine ⟨V,hV,fun i => ?_⟩
    change A i 0 = _
    by_cases hi : i=0
    · subst i; simp [ha0,hr1]
    · simp [hi,hz i hi]
  · intro j _ hj
    rw [hz j hj,mul_zero]
  · simp
