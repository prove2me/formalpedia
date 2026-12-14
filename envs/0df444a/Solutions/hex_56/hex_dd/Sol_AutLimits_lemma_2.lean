-- Prove2me | solution 1 for AutLimits.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:19:33.035316+00:00
-- url     : https://prove2.me/submissions/91d20bd3-094e-4436-96c8-41cb0488bf05

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise
namespace AutLimits

lemma aut_apply_inl {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inl (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp

lemma aut_apply_inr {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inr (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp


lemma alg1 : ∀ a b c d ux uz x : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = a * x →
    b * ux + d * uz = 0 → ux = a * d * x := by decide

lemma alg2 : ∀ a b c d ux uz z : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = 0 →
    b * ux + d * uz = d * z → uz = a * d * z := by decide

lemma det_eq {Q : Type} (V : Q → GL (Fin 2) (ZMod 2)) (i : Q) :
    (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
      = 1 := by
  have h : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det (V i)).ne_zero
    simpa using this
  rw [Matrix.det_fin_two] at h
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = a at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = c at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = b at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = d at *
  revert a b c d
  decide

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma stab_x (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (x : Q → ZMod 2) (hx : x ∈ C.cx) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * x i) ∈ C.cx := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim x (fun _ => 0) with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨hx, C.cz.zero_mem⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun j => (M *ᵥ v) (Sum.inl j)) (fun _ => 0) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨hMv.1, C.cz.zero_mem⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.1 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, add_zero] at e1 e2
  exact (alg1 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart] using e1) (by simpa [xPart, zPart] using e2)).symm

lemma stab_z (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (z : Q → ZMod 2) (hz : z ∈ C.cz) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * z i) ∈ C.cz := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim (fun _ => 0) z with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨C.cx.zero_mem, hz⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun _ => 0) (fun j => (M *ᵥ v) (Sum.inr j)) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨C.cx.zero_mem, hMv.2⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.2 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, zero_add] at e1 e2
  exact (alg2 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart, zPart] using e1) (by simpa [xPart, zPart] using e2)).symm

theorem main (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) :
    (∀ i, ¬ IsExchange1 (V i)) ∨ (∀ i, IsExchange1 (V i)) := by
  set w : Q → ZMod 2 := fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 with hw
  let R : (Q → ZMod 2) → BVec Q →ₗ[ZMod 2] BVec Q := fun t =>
    Matrix.toLin' (Matrix.diagonal fun p : Q ⊕ Q => t (Sum.elim id id p))
  have hR : ∀ t v p, R t v p = t (Sum.elim id id p) * v p := by
    intro t v p
    simp [R, Matrix.mulVec_diagonal]
  have hRw : ∀ v ∈ C.space, R w v ∈ C.space := by
    intro v hv
    rw [C.space_eq] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := stab_x C π V hU _ hv.1
      convert this using 1
      funext i; simp [xPart, hR, hw]
    · have := stab_z C π V hU _ hv.2
      convert this using 1
      funext i; simp [zPart, hR, hw]
  have hsplit : ∀ v, R w v + R (fun i => 1 - w i) v = v := by
    intro v; funext p; simp [hR]; ring
  have hdec : ¬ ({i | w i = 1}.Nonempty ∧ ({i | w i = 1}ᶜ).Nonempty) := by
    intro ⟨hA, hB⟩
    apply hC
    refine ⟨{i | w i = 1}, hA, hB, C.space.map (R w), C.space.map (R fun i => 1 - w i), ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 0 := by
        have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
        exact this _ hi
      simp [hR, hwi]
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 1 := by simpa using hi
      simp [hR, hwi]
    · apply le_antisymm
      · intro v hv
        rw [← hsplit v]
        exact Submodule.mem_sup.2 ⟨R w v, ⟨v, hv, rfl⟩, R (fun i => 1 - w i) v,
          ⟨v, hv, rfl⟩, rfl⟩
      · refine sup_le ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩; exact hRw v hv
        · rintro _ ⟨v, hv, rfl⟩
          have : R (fun i => 1 - w i) v = v - R w v := by
            rw [eq_sub_iff_add_eq, add_comm]; exact hsplit v
          rw [this]; exact C.space.sub_mem hv (hRw v hv)
  have key : ∀ (a d b c : ZMod 2), a * d + b * c = 1 →
      ((a * d = 1 → ¬ (c = 1 ∧ b = 1)) ∧ (a * d ≠ 1 → (c = 1 ∧ b = 1))) := by decide
  by_cases h1 : ∃ i, w i = 1
  · by_cases h2 : ∃ i, w i ≠ 1
    · exact absurd ⟨(let ⟨i, hi⟩ := h1; ⟨i, hi⟩), (let ⟨i, hi⟩ := h2; ⟨i, hi⟩)⟩ hdec
    · left
      push Not at h2
      intro i hex
      exact (key _ _ _ _ (det_eq V i)).1 (h2 i) hex
  · right
    push Not at h1
    intro i
    exact (key _ _ _ _ (det_eq V i)).2 (h1 i)

end

end AutLimits

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : AutLimits.CSSCode Q k)
    (hC : ¬ AutLimits.IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2))
    (hU : AutLimits.Preserves C.toStabilizerCode (AutLimits.autMat π V)) :
    (∀ i, ¬ AutLimits.IsExchange1 (V i)) ∨ (∀ i, AutLimits.IsExchange1 (V i)) :=
  AutLimits.main C hC π V hU
