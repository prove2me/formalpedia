-- Prove2me | solution 1 for AgnosticTNS.Aux.UEX.compression_unitary_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:02:18.934931+00:00
-- url     : https://prove2.me/submissions/30610ea6-57bc-4462-a716-f7930eaf6c03

import Mathlib

namespace AgnosticTNS.Aux.UEXpf

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def ext {k N : ℕ} (u : Fin k → E) : Fin N → E :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else 0

lemma ext_orth {k N : ℕ} (u : Fin k → E) (hu : Orthonormal ℂ u) :
    Orthonormal ℂ (({i : Fin N | i.val < k} : Set (Fin N)).restrict (ext u)) := by
  have e : ({i : Fin N | i.val < k} : Set (Fin N)).restrict (ext u) =
      u ∘ (fun x : ({i : Fin N | i.val < k} : Set (Fin N)) => (⟨x.1.val, x.2⟩ : Fin k)) := by
    funext x
    show ext u x.1 = u ⟨x.1.val, x.2⟩
    unfold ext
    rw [dif_pos (show x.1.val < k from x.2)]
  rw [e]
  refine hu.comp _ ?_
  intro x y h
  simp only [Fin.mk.injEq] at h
  exact Subtype.ext (Fin.ext h)

theorem exists_unitary {k : ℕ} (w : Fin k → E) (hw : Orthonormal ℂ w) (V : Submodule ℂ E)
    (hV : k ≤ finrank ℂ V) : ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (w i) ∈ V := by
  set N := finrank ℂ E
  have hkN : k ≤ N := hV.trans (Submodule.finrank_le V)
  let bV := stdOrthonormalBasis ℂ V
  have hbV : Orthonormal ℂ (fun i : Fin (finrank ℂ V) => bV i) := by
    have := bV.orthonormal
    rwa [show (⇑bV : Fin (finrank ℂ V) → V) = fun i => bV i from rfl] at this
  let v : Fin k → E := fun i => (bV (Fin.castLE hV i) : E)
  have hv : Orthonormal ℂ v := by
    have h1 : Orthonormal ℂ (fun i : Fin k => bV (Fin.castLE hV i)) :=
      bV.orthonormal.comp _ (Fin.castLE_injective hV)
    exact h1.comp_linearIsometry V.subtypeₗᵢ
  have hcard : finrank ℂ E = Fintype.card (Fin N) := by simp [N]
  obtain ⟨b1, hb1⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (ext_orth (N := N) w hw)
  obtain ⟨b2, hb2⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (ext_orth (N := N) v hv)
  refine ⟨b1.repr.trans b2.repr.symm, fun j => ?_⟩
  set i : Fin N := ⟨j.val, lt_of_lt_of_le j.2 hkN⟩
  have hi : i ∈ ({i : Fin N | i.val < k} : Set (Fin N)) := j.2
  have h1 : w j = b1 i := by rw [hb1 i hi]; simp [ext, i]
  have h2 : b2 i = v j := by rw [hb2 i hi]; simp [ext, i]
  rw [h1]
  simp only [LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self,
    OrthonormalBasis.repr_symm_single]
  rw [h2]
  exact (bV (Fin.castLE hV j)).2

end AgnosticTNS.Aux.UEXpf

open AgnosticTNS.Aux.UEXpf in
theorem solution (d Λ : ℕ) (hd : 2 ≤ d) :
    Λ ≤ d ^ max 1 (Nat.clog d Λ) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (k : ℕ) (w : Fin k → E), Orthonormal ℂ w → ∀ V : Submodule ℂ E,
        k ≤ Module.finrank ℂ V → ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (w i) ∈ V := by
  refine ⟨?_, fun k w hw V hV => exists_unitary w hw V hV⟩
  exact (Nat.le_pow_clog (by omega) Λ).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
