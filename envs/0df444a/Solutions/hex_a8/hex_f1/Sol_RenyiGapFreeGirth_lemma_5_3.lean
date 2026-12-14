-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:25:50.438816+00:00
-- url     : https://prove2.me/submissions/5c7d06e8-874c-414d-bd69-7d10b4dba032

import Mathlib
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P2M_a8f1d0a8

abbrev N := FreeGroup (Fin 64 × Fin 32)

/-- Swap first coordinate `0 ↔ i`, fixing the second. -/
def rowSwap (i : Fin 64) : (Fin 64 × Fin 32) ≃ (Fin 64 × Fin 32) :=
  (Equiv.swap (0 : Fin 64) i).prodCongr (Equiv.refl (Fin 32))

/-- The action of `F₆₄` on `N = F(F₆₄ × Fin 32)`: generator `i` swaps rows `0` and `i`. -/
noncomputable def φ : FreeGroup (Fin 64) →* MulAut N :=
  FreeGroup.lift fun i => (FreeGroup.freeGroupCongr (rowSwap i) : MulAut N)

abbrev H := SemidirectProduct N (FreeGroup (Fin 64)) φ

/-- `a_i ↦ inr(of i)`, `b_j ↦ inl(of (0,j))`. -/
noncomputable def Φ : FreeGroup (Fin 64 ⊕ Fin 32) →* H :=
  FreeGroup.lift (Sum.elim
    (fun i => SemidirectProduct.inr (FreeGroup.of i))
    (fun j => SemidirectProduct.inl (FreeGroup.of ((0 : Fin 64), j))))

theorem Phi_inl (i : Fin 64) :
    Φ (FreeGroup.of (Sum.inl i)) = SemidirectProduct.inr (FreeGroup.of i) := by
  rw [Φ, FreeGroup.lift_apply_of]; rfl

theorem Phi_inr (j : Fin 32) :
    Φ (FreeGroup.of (Sum.inr j)) = SemidirectProduct.inl (FreeGroup.of ((0 : Fin 64), j)) := by
  rw [Φ, FreeGroup.lift_apply_of]; rfl

theorem phi_apply (i : Fin 64) (j : Fin 32) :
    (φ (FreeGroup.of i)) (FreeGroup.of ((0 : Fin 64), j)) = FreeGroup.of (i, j) := by
  rw [φ, FreeGroup.lift_apply_of]
  change FreeGroup.map (rowSwap i) (FreeGroup.of ((0 : Fin 64), j)) = FreeGroup.of (i, j)
  rw [FreeGroup.map.of]
  congr 1

/-- The generator images of `cEnc`, `fFun (i,j) = a_i b_j a_i⁻¹`. -/
noncomputable def fFun (ij : Fin 64 × Fin 32) : FreeGroup (Fin 64 ⊕ Fin 32) :=
  FreeGroup.of (Sum.inl ij.1) * FreeGroup.of (Sum.inr ij.2) * (FreeGroup.of (Sum.inl ij.1))⁻¹

theorem hcEnc : cEnc = FreeGroup.lift fFun := rfl

/-- `Φ ∘ cEnc = inl`. -/
theorem comp_eq_inl : Φ.comp cEnc = (SemidirectProduct.inl : N →* H) := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro ⟨i, j⟩
  rw [MonoidHom.comp_apply, hcEnc, FreeGroup.lift_apply_of]
  show Φ (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr j)
      * (FreeGroup.of (Sum.inl i))⁻¹) = SemidirectProduct.inl (FreeGroup.of (i, j))
  rw [map_mul, map_mul, map_inv, Phi_inl, Phi_inr,
    ← phi_apply i j, SemidirectProduct.inl_aut, map_inv]

theorem cEnc_injective : Function.Injective cEnc := by
  intro w w' hww'
  have h2 : (Φ.comp cEnc) w = (Φ.comp cEnc) w' := by
    simp only [MonoidHom.comp_apply, hww']
  rw [comp_eq_inl] at h2
  exact SemidirectProduct.inl_injective h2

theorem norm_prod_le (M : List (FreeGroup (Fin 64 ⊕ Fin 32))) :
    (M.prod).norm ≤ (M.map FreeGroup.norm).sum := by
  induction M with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have := FreeGroup.norm_mul_le a t.prod
    omega

theorem norm_f_le (ij : Fin 64 × Fin 32) : (fFun ij).norm ≤ 3 := by
  have hA : (FreeGroup.of (Sum.inl ij.1) : FreeGroup (Fin 64 ⊕ Fin 32)).norm = 1 :=
    FreeGroup.norm_of _
  have hB : (FreeGroup.of (Sum.inr ij.2) : FreeGroup (Fin 64 ⊕ Fin 32)).norm = 1 :=
    FreeGroup.norm_of _
  have hinv : ((FreeGroup.of (Sum.inl ij.1))⁻¹ : FreeGroup (Fin 64 ⊕ Fin 32)).norm = 1 := by
    rw [FreeGroup.norm_inv_eq]; exact FreeGroup.norm_of _
  have h1 := FreeGroup.norm_mul_le
    (FreeGroup.of (Sum.inl ij.1) * FreeGroup.of (Sum.inr ij.2))
    ((FreeGroup.of (Sum.inl ij.1))⁻¹ : FreeGroup (Fin 64 ⊕ Fin 32))
  have h2 := FreeGroup.norm_mul_le
    (FreeGroup.of (Sum.inl ij.1)) (FreeGroup.of (Sum.inr ij.2) : FreeGroup (Fin 64 ⊕ Fin 32))
  rw [fFun]
  omega

theorem norm_g_le (x : (Fin 64 × Fin 32) × Bool) :
    (cond x.2 (fFun x.1) (fFun x.1)⁻¹).norm ≤ 3 := by
  cases hb : x.2 with
  | true => simpa using norm_f_le x.1
  | false => simp only [cond_false, FreeGroup.norm_inv_eq]; exact norm_f_le x.1

theorem norm_bound (w : FreeGroup (Fin 64 × Fin 32)) : (cEnc w).norm ≤ 3 * w.norm := by
  have key : cEnc w = (w.toWord.map (fun x => cond x.2 (fFun x.1) (fFun x.1)⁻¹)).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [hcEnc, FreeGroup.lift_mk]
  rw [key]
  refine le_trans (norm_prod_le _) ?_
  rw [List.map_map]
  show (w.toWord.map (fun x => (cond x.2 (fFun x.1) (fFun x.1)⁻¹).norm)).sum ≤ 3 * w.toWord.length
  generalize w.toWord = L
  induction L with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have hx := norm_g_le x
    omega

end P2M_a8f1d0a8

theorem solution :
    Function.Injective cEnc ∧ ∀ w : FreeGroup (Fin 64 × Fin 32), (cEnc w).norm ≤ 3 * w.norm :=
  ⟨P2M_a8f1d0a8.cEnc_injective, P2M_a8f1d0a8.norm_bound⟩
