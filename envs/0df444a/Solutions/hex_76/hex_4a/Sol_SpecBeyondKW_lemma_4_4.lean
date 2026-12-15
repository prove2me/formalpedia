-- Prove2me | solution 1 for SpecBeyondKW.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:22:51.248232+00:00
-- url     : https://prove2.me/submissions/dbc683c3-df93-4930-9dc2-9b434b9d7508

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW_L44

open MixedCloning.Optimal

/-- `B` on the registers in `S`, identity elsewhere. -/
def MS {D ℓ : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (S : Finset (Fin ℓ)) :
    Matrix (Fin ℓ → Fin D) (Fin ℓ → Fin D) ℂ :=
  Matrix.of fun i j => ∏ t, if t ∈ S then B (i t) (j t) else (1 : Matrix (Fin D) (Fin D) ℂ) (i t) (j t)

lemma tensorPower_expand {D ℓ : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (ε : ℂ) :
    tensorPower ℓ (1 + ε • B) = ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset, ε ^ S.card • MS B S := by
  ext i j
  simp only [tensorPower, Matrix.sum_apply, Matrix.smul_apply, MS, Matrix.of_apply, smul_eq_mul]
  have : ∀ t, (1 + ε • B) (i t) (j t)
      = ε * B (i t) (j t) + (1 : Matrix (Fin D) (Fin D) ℂ) (i t) (j t) := by
    intro t; simp [Matrix.add_apply, add_comm]
  simp_rw [this]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const]
  have h1 : Finset.univ.filter (fun t : Fin ℓ => t ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun t : Fin ℓ => t ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1, h2]; ring

lemma A_inv {D ℓ : ℕ} (A : Matrix (Fin ℓ → Fin D) (Fin ℓ → Fin D) ℂ)
    (hA : ∀ π : Equiv.Perm (Fin ℓ), A * permMatrix ℓ π = permMatrix ℓ π * A)
    (p : Equiv.Perm (Fin ℓ)) (i j : Fin ℓ → Fin D) : A (i ∘ p) (j ∘ p) = A i j := by
  have h := congrFun (congrFun (hA p) i) (j ∘ p)
  simp only [Matrix.mul_apply, permMatrix] at h
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h
  have e : ∀ k : Fin ℓ → Fin D, (i = k ∘ ⇑p.symm) ↔ (k = i ∘ p) := by
    intro k; constructor
    · rintro rfl; funext x; simp
    · rintro rfl; funext x; simp
  simp_rw [e] at h
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h
  have : (j ∘ p) ∘ p.symm = j := by funext x; simp
  rw [this] at h
  exact h.symm

lemma MS_perm {D ℓ : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (S T : Finset (Fin ℓ))
    (p : Equiv.Perm (Fin ℓ)) (hp : ∀ u, p.symm u ∈ S ↔ u ∈ T) (i j : Fin ℓ → Fin D) :
    MS B S (j ∘ p) (i ∘ p) = MS B T j i := by
  unfold MS
  rw [Matrix.of_apply, Matrix.of_apply, ← Equiv.prod_comp p.symm]
  refine Finset.prod_congr rfl fun u _ => ?_
  have h1 : (j ∘ p) (p.symm u) = j u := by simp
  have h2 : (i ∘ p) (p.symm u) = i u := by simp
  rw [h1, h2, if_congr (hp u) rfl rfl]

lemma trace_MS_perm {D ℓ : ℕ} (A : Matrix (Fin ℓ → Fin D) (Fin ℓ → Fin D) ℂ)
    (hA : ∀ π : Equiv.Perm (Fin ℓ), A * permMatrix ℓ π = permMatrix ℓ π * A)
    (B : Matrix (Fin D) (Fin D) ℂ) (S T : Finset (Fin ℓ)) (p : Equiv.Perm (Fin ℓ))
    (hp : ∀ u, p.symm u ∈ S ↔ u ∈ T) :
    (A * MS B S).trace = (A * MS B T).trace := by
  let e : (Fin ℓ → Fin D) ≃ (Fin ℓ → Fin D) :=
    { toFun := fun i => i ∘ p, invFun := fun i => i ∘ p.symm,
      left_inv := fun i => by funext x; simp, right_inv := fun i => by funext x; simp }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [A_inv A hA]
  congr 1
  exact MS_perm B S T p hp i j

lemma exists_perm {ℓ : ℕ} (S T : Finset (Fin ℓ)) (h : S.card = T.card) :
    ∃ p : Equiv.Perm (Fin ℓ), ∀ u, p.symm u ∈ S ↔ u ∈ T := by
  classical
  have c1 : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ S} := by
    simp [h]
  have c2 : Fintype.card {x // ¬ x ∈ T} = Fintype.card {x // ¬ x ∈ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h]
  let σ : Equiv.Perm (Fin ℓ) :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq c1) (Fintype.equivOfCardEq c2)
  refine ⟨σ.symm, fun u => ?_⟩
  rw [Equiv.symm_symm]
  by_cases hu : u ∈ T
  · simp only [hu, iff_true]
    have : σ u = ((Fintype.equivOfCardEq c1) ⟨u, hu⟩ : Fin ℓ) := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl, hu]
    rw [this]; exact ((Fintype.equivOfCardEq c1) ⟨u, hu⟩).2
  · simp only [hu, iff_false]
    have : σ u = ((Fintype.equivOfCardEq c2) ⟨u, hu⟩ : Fin ℓ) := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl, hu]
    rw [this]; exact ((Fintype.equivOfCardEq c2) ⟨u, hu⟩).2

end SpecBeyondKW_L44

open MixedCloning.Optimal SpecBeyondKW_L44 in
theorem solution (D ℓ : ℕ) (A : Matrix (Fin ℓ → Fin D) (Fin ℓ → Fin D) ℂ)
    (hA : ∀ π : Equiv.Perm (Fin ℓ), A * permMatrix ℓ π = permMatrix ℓ π * A)
    (B : Matrix (Fin D) (Fin D) ℂ) (ε : ℂ) :
    (A * tensorPower ℓ (1 + ε • B)).trace =
      ∑ m ∈ Finset.range (ℓ + 1), ε ^ m * (ℓ.choose m : ℂ) *
        (A * Matrix.of (fun i j : Fin ℓ → Fin D => ∏ t : Fin ℓ,
          if t.val < m then B (i t) (j t) else (1 : Matrix (Fin D) (Fin D) ℂ) (i t) (j t))).trace := by
  classical
  let T : ℕ → Finset (Fin ℓ) := fun m => Finset.univ.filter (fun t : Fin ℓ => t.val < m)
  have hT : ∀ m, Matrix.of (fun i j : Fin ℓ → Fin D => ∏ t : Fin ℓ,
      if t.val < m then B (i t) (j t) else (1 : Matrix (Fin D) (Fin D) ℂ) (i t) (j t))
        = MS B (T m) := by
    intro m; ext i j; simp [MS, T]
  have hcard : ∀ S : Finset (Fin ℓ), (T S.card).card = S.card := by
    intro S
    simp only [T, Fin.card_filter_val_lt]
    have := S.card_le_univ; simp at this; omega
  rw [tensorPower_expand, Matrix.mul_sum, Matrix.trace_sum]
  have step : ∀ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
      (A * ε ^ S.card • MS B S).trace = ε ^ S.card * (A * MS B (T S.card)).trace := by
    intro S _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    obtain ⟨p, hp⟩ := exists_perm S (T S.card) (hcard S).symm
    rw [trace_MS_perm A hA B S (T S.card) p hp]
  rw [Finset.sum_congr rfl step,
    Finset.sum_powerset_apply_card (fun m => ε ^ m * (A * MS B (T m)).trace)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hT]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring
