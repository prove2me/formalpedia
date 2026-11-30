-- Prove2me | solution 1 for PositivityTheory.Xgn.char_zero_free_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:40:55.947892+00:00
-- url     : https://prove2.me/submissions/60bbc602-a123-4f1f-aa9f-347f7c882420

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_2f.hex_fa.Thm_PositivityTheory_Xgn_CharZeroFreeModule_conj_of_charpoly_eq
import Theorems.hex_1a.hex_9a.Thm_PositivityTheory_Xgn_CharZeroFreeModule_charpoly_compLeft
import Theorems.hex_d3.hex_37.Thm_PositivityTheory_Xgn_CharZeroFreeModule_rho_semisimple
import Theorems.hex_84.hex_6e.Thm_PositivityTheory_Xgn_CharZeroFreeModule_exists_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory.Xgn.CharZeroFreeModule
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (k W : Type) [Field k] [CharZero k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (r : ℕ) (ρ : 𝓞 E →+* Module.End k W), (∀ a : 𝓞 E, (ρ a).charpoly = ((Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom k)) ^ r) → ∃ x : Fin r → W, LinearIndependent k (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) ∧ Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) = ⊤ := by
  intro E _ _ k W _ _ _ _ _ r ρ hρ
  obtain ⟨a, ha⟩ := exists_gen E
  let ρ0 : 𝓞 E →+* Module.End k (Fin r → TensorProduct ℤ k (𝓞 E)) :=
    (Algebra.lsmul k k (Fin r → TensorProduct ℤ k (𝓞 E)) :
      TensorProduct ℤ k (𝓞 E) →ₐ[k] _).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := k) (B := 𝓞 E)).toRingHom
  have hρ0 : ∀ b v i, ρ0 b v i = ((1 : k) ⊗ₜ[ℤ] b) * v i := fun _ _ _ => rfl
  have hc : (ρ0 a).charpoly = (ρ a).charpoly := by
    have h1 : ρ0 a = LinearMap.compLeft
        (LinearMap.baseChange k (Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E))) (Fin r) := by
      rw [Algebra.baseChange_lmul]
      rfl
    rw [hρ a, h1, charpoly_compLeft, LinearMap.charpoly_baseChange]
    rfl
  obtain ⟨e, he⟩ := conj_of_charpoly_eq _ _ (rho_semisimple ρ0 a) (rho_semisimple ρ a) hc
  have hp : ∀ (P : Polynomial ℤ) v, e (ρ0 (Polynomial.aeval a P) v) =
      ρ (Polynomial.aeval a P) (e v) := by
    intro P
    induction P using Polynomial.induction_on with
    | C c =>
      intro v
      rw [Polynomial.aeval_C, eq_intCast, map_intCast, map_intCast, Module.End.intCast_apply,
        Module.End.intCast_apply, map_zsmul]
    | add p q hp hq => intro v; simp [hp, hq]
    | monomial n c h =>
      intro v
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval a), Polynomial.aeval_X, map_mul ρ0,
        map_mul ρ, Module.End.mul_apply, Module.End.mul_apply, h, he]
  have hb : ∀ b v, e (ρ0 b v) = ρ b (e v) := by
    intro b v
    obtain ⟨N, P, hN, h⟩ := ha b
    have := hp P v
    rw [← h, map_zsmul, map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul,
      ← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k] at this
    exact smul_right_injective W (Int.cast_ne_zero.mpr hN) this
  let B := ((Pi.basis fun _ : Fin r => (RingOfIntegers.basis E).baseChange k).reindex
    (Equiv.sigmaEquivProd _ _)).map e
  have hB : (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      ρ (RingOfIntegers.basis E q.2) (e (Pi.single q.1 1))) = B := by
    funext ⟨i, j⟩
    simp only [B, Module.Basis.map_apply, Module.Basis.reindex_apply]
    rw [← hb]
    congr 1
    funext l
    rw [hρ0]
    simp only [Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, Module.Basis.baseChange_apply]
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  refine ⟨fun i => e (Pi.single i 1), ?_, ?_⟩
  · rw [hB]; exact B.linearIndependent
  · rw [hB]; exact B.span_eq
end PositivityTheory.Xgn
