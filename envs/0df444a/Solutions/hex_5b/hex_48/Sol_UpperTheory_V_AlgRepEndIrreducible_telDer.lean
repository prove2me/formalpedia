-- Prove2me | solution 1 for UpperTheory.V.AlgRepEndIrreducible.telDer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:32.199467+00:00
-- url     : https://prove2.me/submissions/cc8ea9da-6a30-4c96-b4ff-73882e6afa4e

import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_a7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TelDer
import Theorems.hex_a0.hex_c4.Thm_UpperTheory_V_AlgRepEndIrreducible_rp_succ
import Theorems.hex_29.hex_c6.Thm_UpperTheory_V_AlgRepEndIrreducible_rp_zero
import Theorems.hex_2e.hex_00.Thm_UpperTheory_V_AlgRepEndIrreducible_tel_succ
import Theorems.hex_25.hex_08.Thm_UpperTheory_V_AlgRepEndIrreducible_tel_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
private theorem rpDer {X M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M]
    (D : Module.End ℂ M) (g : X → X) (n : ℕ) :
    ∀ (b : Fin n → X →ₗ[ℂ] Module.End ℂ M), (∀ i y, D * b i y - b i y * D = b i (g y)) → ∀ x : Fin n → X,
      D * rp n b x = rp n b x * D + ∑ k, rp n b (Function.update x k (g (x k))) := by
  induction n with
  | zero => intro b _ x; simp [rp_zero]
  | succ n ih =>
    intro b hb x
    have h1 := ih (Fin.tail b) (fun i y => hb i.succ y) (Fin.tail x)
    have h0 : D * b 0 (x 0) = b 0 (x 0) * D + b 0 (g (x 0)) := by rw [← hb]; abel
    rw [Fin.sum_univ_succ]
    simp only [rp_succ, Fin.tail_update_zero, Fin.tail_update_succ, Function.update_self,
      Function.update_of_ne (Fin.succ_ne_zero _).symm]
    rw [← mul_assoc, h1, add_mul, mul_assoc, h0, Finset.sum_mul, mul_add, mul_assoc, add_assoc]
    rfl
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
theorem solution :
    ∀ (X M : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M] (n : ℕ) (a b : Fin n → X →ₗ[ℂ] Module.End ℂ M) (D : Module.End ℂ M) (g : X → X),
      (∀ i y, D * a i y - a i y * D = a i (g y)) → (∀ i y, D * b i y - b i y * D = b i (g y)) →
      ∀ f f' : X →ₗ[ℂ] M, (∀ y, D (f y) = f' y + f (g y)) → ∀ x : Fin n → X,
        D (tel n a b f x) = tel n a b f' x + ∑ k, tel n a b f (Function.update x k (g (x k))) := by
  intro X M _ _ _ _ n
  induction n with
  | zero => intro a b D g _ _ f f' _ x; simp [tel_zero]
  | succ n ih =>
    intro a b D g ha hb f f' hf x
    have h1 := ih (Fin.tail a) (Fin.tail b) D g (fun i y => ha i.succ y) (fun i y => hb i.succ y) f f' hf (Fin.tail x)
    have h2 := rpDer D g n (Fin.tail b) (fun i y => hb i.succ y) (Fin.tail x)
    have h0 : ∀ m, D (a 0 (x 0) m) = a 0 (x 0) (D m) + a 0 (g (x 0)) m := by
      intro m
      rw [← ha]
      simp
    have h3 : ∀ m, D (rp n (Fin.tail b) (Fin.tail x) m) = rp n (Fin.tail b) (Fin.tail x) (D m) +
        ∑ k : Fin n, rp n (Fin.tail b) (Function.update (Fin.tail x) k (g (x k.succ))) m := by
      intro m
      have := LinearMap.congr_fun h2 m
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply] at this
      exact this
    have h4 : D (tel n (Fin.tail a) (Fin.tail b) f (Fin.tail x)) = tel n (Fin.tail a) (Fin.tail b) f' (Fin.tail x) +
        ∑ k : Fin n, tel n (Fin.tail a) (Fin.tail b) f (Function.update (Fin.tail x) k (g (x k.succ))) := h1
    rw [Fin.sum_univ_succ]
    simp only [tel_succ, Fin.tail_update_zero, Fin.tail_update_succ, Function.update_self,
      Function.update_of_ne (Fin.succ_ne_zero _).symm]
    rw [map_add, h0, h3, h4, hf, map_add, map_add, map_sum, Finset.sum_add_distrib]
    abel
