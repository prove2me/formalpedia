-- Prove2me | solution 1 for GlobalTheory.LcSemisimple.chain_aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:12:43.691812+00:00
-- url     : https://prove2.me/submissions/ebb54437-5c50-4208-a81f-cb4019eb81d9

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGradedStatement
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAddStatement
import Definitions.hex_42.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvalues
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcSemisimple
namespace GlobalTheory.LcSemisimple
theorem _root_.solution : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (F : ℤ → Submodule K V) (lam : ℤ → K) (W W' : Submodule K V) (a b : ℤ) (J : Finset ℤ), a ≤ b → (∀ j, ∀ x ∈ F j, T x - lam j • x ∈ F (j + 1)) → (∀ x ∈ W, T x ∈ W) → (∀ x ∈ W', T x ∈ W') → W ≤ W' → F b ≤ W → W' ≤ F a → (∀ j, a ≤ j → j < b → j ∉ J → W' ⊓ F j ≤ W ⊓ F j ⊔ F (j + 1)) → ∀ x ∈ W', Polynomial.aeval T (∏ j ∈ J, (Polynomial.X - Polynomial.C (lam j))) x ∈ W := by
  intro K V _ _ _ T F lam W W' a b J hab hstep hW hW' hWW' hb ha hJ
  classical
  have hWq : ∀ (q : Polynomial K), ∀ w ∈ W, Polynomial.aeval T q w ∈ W := by
    intro q
    refine Polynomial.induction_on q (fun c w hw => ?_) (fun p q hp hq w hw => ?_)
      (fun n c ih w hw => ?_)
    · simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c hw
    · simpa using W.add_mem (hp w hw) (hq w hw)
    · have e1 : Polynomial.aeval T (Polynomial.C c * Polynomial.X ^ (n + 1)) w =
          Polynomial.aeval T (Polynomial.C c * Polynomial.X ^ n) (T w) := by
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
      rw [e1]
      exact ih _ (hW w hw)
  have key : ∀ n : ℕ, (n : ℤ) ≤ b - a → ∀ J' : Finset ℤ,
      (∀ j ∈ J, b - n ≤ j → j < b → j ∈ J') → ∀ x ∈ W' ⊓ F (b - n),
      Polynomial.aeval T (∏ j ∈ J', (Polynomial.X - Polynomial.C (lam j))) x ∈ W := by
    intro n
    induction n with
    | zero =>
      intro _ J' _ x hx
      exact hWq _ x (hb (by simpa using (Submodule.mem_inf.1 hx).2))
    | succ n ih =>
      intro hn J' hJ' x hx
      obtain ⟨k, hk⟩ : ∃ k, k = b - ((n + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hk] at hx
      have hk' : k = b - n - 1 := by rw [hk]; push_cast; ring
      have hk1 : k + 1 = b - n := by omega
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      by_cases hkJ : k ∈ J'
      · rw [← Finset.prod_erase_mul J' _ hkJ, map_mul, Module.End.mul_apply]
        have hy : T x - lam k • x ∈ W' ⊓ F (b - n) :=
          Submodule.mem_inf.2 ⟨W'.sub_mem (hW' x hx1) (W'.smul_mem _ hx1), hk1 ▸ hstep k x hx2⟩
        have h2 : Polynomial.aeval T (Polynomial.X - Polynomial.C (lam k)) x = T x - lam k • x := by
          simp [Algebra.algebraMap_eq_smul_one]
        rw [h2]
        refine ih (by omega) (J'.erase k) (fun j hj h1 h3 => Finset.mem_erase.2 ⟨by omega,
          hJ' j hj (by push_cast; omega) h3⟩) _ hy
      · have hkJ0 : k ∉ J := fun h => hkJ (hJ' k h (by push_cast; omega) (by omega))
        have h1 := hJ k (by push_cast at hn; omega) (by omega) hkJ0 (Submodule.mem_inf.2 ⟨hx1, hx2⟩)
        obtain ⟨w, hw, f, hf, rfl⟩ := Submodule.mem_sup.1 h1
        rw [map_add]
        have hf' : f ∈ W' ⊓ F (b - n) := by
          refine Submodule.mem_inf.2 ⟨?_, hk1 ▸ hf⟩
          simpa using W'.sub_mem hx1 (hWW' (Submodule.mem_inf.1 hw).1)
        exact W.add_mem (hWq _ w (Submodule.mem_inf.1 hw).1)
          (ih (by omega) J' (fun j hj h3 h4 => hJ' j hj (by push_cast; omega) h4) f hf')
  intro x hx
  refine key (b - a).toNat (by omega) J (fun j hj _ _ => hj) x (Submodule.mem_inf.2 ⟨hx, ?_⟩)
  rw [show b - ((b - a).toNat : ℤ) = a by omega]
  exact ha hx
end GlobalTheory.LcSemisimple
