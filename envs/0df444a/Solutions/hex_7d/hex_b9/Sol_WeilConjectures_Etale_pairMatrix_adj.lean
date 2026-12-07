-- Prove2me | solution 1 for WeilConjectures.Etale.pairMatrix_adj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.843313+00:00
-- url     : https://prove2.me/submissions/6dc3498b-6995-47bc-823e-e2f74f4eae87

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
import Definitions.hex_94.hex_42.Def_WeilConjectures_Etale_TateMatrix
set_option autoImplicit false

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

lemma _root_.WeilConjectures.Etale.tateEquiv_symm_single (ν : ℕ) (i : Fin r) :
    (WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm (Pi.single i 1) = WeilConjectures.Etale.tb hdiv hcard ν i := by
  rw [WeilConjectures.Etale.tateEquiv_symm_apply, Fintype.linearCombination_apply_single, one_smul]

lemma _root_.WeilConjectures.Etale.tateEquiv_tb (ν : ℕ) (i : Fin r) :
    WeilConjectures.Etale.tateEquiv hdiv hcard ν (WeilConjectures.Etale.tb hdiv hcard ν i) = Pi.single i 1 := by
  rw [← WeilConjectures.Etale.tateEquiv_symm_single, AddEquiv.apply_symm_apply]


lemma _root_.WeilConjectures.Etale.addHom_tateEquiv_symm (ν : ℕ) (g : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
    (v : Fin r → ZMod (ℓ ^ (ν + 1))) :
    g ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm v) = ∑ i, v i * g (WeilConjectures.Etale.tb hdiv hcard ν i) := by
  rw [WeilConjectures.Etale.tateEquiv_symm_apply, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (g.toZModLinearMap (ℓ ^ (ν + 1))).map_smul (v i) _

variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

lemma _root_.WeilConjectures.Etale.map_pairMatrix_apply (ν : ℕ) (i j : Fin r) :
    (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map (PadicInt.toZModPow (ν + 1)) i j =
      β ν (WeilConjectures.Etale.tb hdiv hcard ν i) (WeilConjectures.Etale.tb hdiv hcard ν j) :=
  WeilConjectures.Etale.toZModPow_padicLimit _ _ ν


theorem _root_.WeilConjectures.Etale.pair_eq_dotProduct (ν : ℕ) (x y : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) :
    β ν x y = WeilConjectures.Etale.tateEquiv hdiv hcard ν x ⬝ᵥ
      ((WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map (PadicInt.toZModPow (ν + 1))).mulVec
        (WeilConjectures.Etale.tateEquiv hdiv hcard ν y) := by
  obtain ⟨v, rfl⟩ := (WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm.surjective x
  obtain ⟨w, rfl⟩ := (WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm.surjective y
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    WeilConjectures.Etale.addHom_tateEquiv_symm hdiv hcard ν (β ν ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm v)) w]
  have h := fun j ↦ WeilConjectures.Etale.addHom_tateEquiv_symm hdiv hcard ν ((β ν).flip (WeilConjectures.Etale.tb hdiv hcard ν j)) v
  simp only [AddMonoidHom.flip_apply] at h
  simp only [h, dotProduct, Matrix.mulVec, WeilConjectures.Etale.map_pairMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring


lemma _root_.WeilConjectures.Etale.dotProduct_mulVec_single {R : Type*} [CommRing R] (M N P : Matrix (Fin r) (Fin r) R)
    (i j : Fin r) :
    M.mulVec (Pi.single i 1) ⬝ᵥ N.mulVec (P.mulVec (Pi.single j 1)) = (M.transpose * N * P) i j := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.mul_assoc,
    Matrix.mul_apply, dotProduct]
  rfl


lemma _root_.WeilConjectures.Etale.padic_ext {x y : ℤ_[ℓ]}
    (h : ∀ ν, PadicInt.toZModPow (ν + 1) x = PadicInt.toZModPow (ν + 1) y) : x = y := by
  refine PadicInt.ext_of_toZModPow.1 fun n ↦ ?_
  cases n with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero ℓ)
    exact Subsingleton.elim _ _
  | succ ν => exact h ν

lemma _root_.WeilConjectures.Etale.map_entry {ν : ℕ} (f : ℤ_[ℓ] →+* ZMod (ℓ ^ (ν + 1))) (M : Matrix (Fin r) (Fin r) ℤ_[ℓ]) (i j : Fin r) :
    f (M i j) = M.map f i j := rfl

theorem _root_.solution (ψ φ : A →+ A)
    (hadj : ∀ ν x y, β ν (WeilConjectures.Etale.torsMap ψ _ x) y = β ν x (WeilConjectures.Etale.torsMap φ _ y)) :
    (WeilConjectures.Etale.tateMatrix hdiv hcard ψ).transpose * WeilConjectures.Etale.pairMatrix hdiv hcard β hβ =
      WeilConjectures.Etale.pairMatrix hdiv hcard β hβ * WeilConjectures.Etale.tateMatrix hdiv hcard φ := by
  ext i j
  refine WeilConjectures.Etale.padic_ext fun ν ↦ ?_
  set f := PadicInt.toZModPow (p := ℓ) (ν + 1)
  rw [WeilConjectures.Etale.map_entry f, WeilConjectures.Etale.map_entry f, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have h1 := WeilConjectures.Etale.dotProduct_mulVec_single ((WeilConjectures.Etale.tateMatrix hdiv hcard ψ).map f)
    ((WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map f) 1 i j
  have h2 := WeilConjectures.Etale.dotProduct_mulVec_single 1 ((WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).map f)
    ((WeilConjectures.Etale.tateMatrix hdiv hcard φ).map f) i j
  rw [Matrix.mul_one] at h1
  rw [Matrix.transpose_one, Matrix.one_mul] at h2
  rw [← h1, ← h2, Matrix.one_mulVec, Matrix.one_mulVec, ← WeilConjectures.Etale.tateEquiv_tb hdiv hcard ν i,
    ← WeilConjectures.Etale.tateEquiv_tb hdiv hcard ν j, ← WeilConjectures.Etale.tateEquiv_torsMap, ← WeilConjectures.Etale.tateEquiv_torsMap,
    ← WeilConjectures.Etale.pair_eq_dotProduct, ← WeilConjectures.Etale.pair_eq_dotProduct, hadj]

end WeilConjectures.Etale

end

end
