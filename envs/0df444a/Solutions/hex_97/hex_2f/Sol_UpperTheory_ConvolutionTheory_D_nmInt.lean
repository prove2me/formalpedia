-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.nmInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:31.027213+00:00
-- url     : https://prove2.me/submissions/09b2b007-d360-47b3-85b2-a7aa355daa4c

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
import Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
import Definitions.hex_97.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
import Theorems.hex_b9.hex_c2.Thm_UpperTheory_ConvolutionTheory_D_nmCent
import Theorems.hex_b6.hex_a9.Thm_UpperTheory_ConvolutionTheory_D_nmInj
import Theorems.hex_9f.hex_9b.Thm_UpperTheory_ConvolutionTheory_D_nmPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
private theorem cp_map {S R : Type} [CommRing S] [CommRing R] {n : ℕ} (j : S →+* R) (g : GL (Fin n) S) :
    cp (Matrix.GeneralLinearGroup.map j g) = (cp g).map j := by
  unfold cp
  rw [← Matrix.charpoly_map]
  rfl
private theorem cp_conj {R : Type} [CommRing R] {n : ℕ} (x g : GL (Fin n) R) :
    cp (x⁻¹ * g * x) = cp g := by
  unfold cp
  rw [Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
section
variable {O S k R : Type} [CommRing O] [CommRing S] [Algebra O S] [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
private theorem map_sg (j : S →+* R) (s : S ≃ₐ[O] S) (σ : R ≃ₐ[k] R) (h : ∀ x, j (s x) = σ (j x))
    (g : GL (Fin n) S) :
    Matrix.GeneralLinearGroup.map j (sg s g) = sg σ (Matrix.GeneralLinearGroup.map j g) := by
  ext a b
  exact h _
private theorem pow_comp (j : S →+* R) (s : S ≃ₐ[O] S) (σ : R ≃ₐ[k] R) (h : ∀ x, j (s x) = σ (j x))
    (m : ℕ) : ∀ x, j ((s ^ m) x) = (σ ^ m) (j x) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h]
private theorem map_nm (j : S →+* R) (s : S ≃ₐ[O] S) (σ : R ≃ₐ[k] R) (h : ∀ x, j (s x) = σ (j x))
    (q : ℕ) (g : GL (Fin n) S) :
    Matrix.GeneralLinearGroup.map j (nm s q g) = nm σ q (Matrix.GeneralLinearGroup.map j g) := by
  unfold nm
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  exact map_sg j (s ^ m) (σ ^ m) (pow_comp j s σ h m) g
private theorem map_up (i : O →+* k) (j : S →+* R) (h : ∀ x, j (algebraMap O S x) = algebraMap k R (i x))
    (g : GL (Fin n) O) :
    Matrix.GeneralLinearGroup.map j (up S g) = up R (Matrix.GeneralLinearGroup.map i g) := by
  ext a b
  exact h _
end
end UpperTheory.ConvolutionTheory.D
end

set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.D.NmInt := by
  intro O S k R _ _ _ _ _ _ _ i j s σ q hs hσ hj hjs hji n a a' γ hγ ha x hx
  have h1 : cp (nm s q a') = cp (nm s q a) := by
    apply Polynomial.map_injective j hj
    rw [← cp_map, ← cp_map, map_nm j s σ hjs, map_nm j s σ hjs, ← hx,
      (nmPoly k R σ q hσ n _).2, cp_conj]
  have h2 : (cp (nm s q a)).Separable := by
    rw [ha, up, cp_map]
    exact hγ.map
  obtain ⟨u, hu⟩ := nmInj O S s q hs n a a' h2 h1
  have h3 : (cp (Matrix.GeneralLinearGroup.map i γ)).Separable := by
    rw [cp_map]
    exact hγ.map
  have h4 : nm σ q (Matrix.GeneralLinearGroup.map j a) = up R (Matrix.GeneralLinearGroup.map i γ) := by
    rw [← map_nm j s σ hjs, ha, map_up i j hji]
  have h5 : sgConj σ (x * (Matrix.GeneralLinearGroup.map j u)⁻¹) (Matrix.GeneralLinearGroup.map j a) =
      Matrix.GeneralLinearGroup.map j a := by
    rw [hu, sgConj, sgConj, map_mul, map_mul, map_inv, map_sg j s σ hjs] at hx
    rw [sgConj, map_mul, map_inv]
    calc _ = Matrix.GeneralLinearGroup.map j u * (x⁻¹ * Matrix.GeneralLinearGroup.map j a * sg σ x) *
          (sg σ (Matrix.GeneralLinearGroup.map j u))⁻¹ := by group
      _ = _ := by rw [hx]; group
  obtain ⟨t, ht, hxt⟩ := (nmCent k R σ q hσ n _ _ h3 h4 _).1 h5
  exact ⟨t, u, ht, by rw [← hxt]; group⟩
end UpperTheory.ConvolutionTheory.D
