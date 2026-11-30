-- Prove2me | solution 1 for NUS.compression_bot_case
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:22.002699+00:00
-- url     : https://prove2.me/submissions/30362645-2855-4d80-9019-115142966b0f

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution (C p n : ℕ) (S : MinimalNUS p n) (P : S.Pairing)
    (_hC : 0 < C)
    (hbound : (n : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ (n : ℤ) ^ C := by
  classical
  refine ⟨n, ⊥, bot_le, ?_, by simp, hbound, ?_⟩
  · intro v c hc hcv
    simpa only [Submodule.mem_bot] using (smul_eq_zero.mp hcv).resolve_left hc
  · let e : (Fin n → ℤ) ≃ₗ[ℤ] ((Fin n → ℤ) ⧸ (⊥ : Submodule ℤ (Fin n → ℤ))) :=
      LinearEquiv.ofBijective (⊥ : Submodule ℤ (Fin n → ℤ)).mkQ
        ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ],
          Submodule.mkQ_surjective _⟩
    let b := (Pi.basisFun ℤ (Fin n)).map e
    refine ⟨b, ?_⟩
    intro i
    have he : e.symm (Submodule.Quotient.mk (Pi.single i 1)) = Pi.single i 1 := by
      rw [e.symm_apply_eq]
      rfl
    have hsum : ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| = 1 := by
      simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, he]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    rw [hsum]
    have hn : (1 : ℤ) ≤ n := by exact_mod_cast S.two_le.trans' (by omega)
    exact one_le_pow₀ hn
end NUS
