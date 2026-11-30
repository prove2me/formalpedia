-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:06:43.055657+00:00
-- url     : https://prove2.me/submissions/3ea36f9c-95ce-4961-835a-d22afa66b9f8

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
import Theorems.hex_11.hex_df.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_of_linearEquiv
import Theorems.hex_a0.hex_de.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_prod
import Theorems.hex_51.hex_a8.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_fin_pi
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_of_pow_smul_eq_zero
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_CompanionTheory_TensorComplete_exists_pow_smul_directSum_eq_zero
import Theorems.hex_e6.hex_f0.Thm_GlobalTheory_CompanionTheory_TensorComplete_pow_natCast_smul_tensor_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorComplete
namespace GlobalTheory.CompanionTheory.TensorComplete
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R O : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsLocalRing R] [CommRing O] [Algebra R O]
    [IsAdicComplete (Ideal.span {(p : O)}) O],
    (p : R) ≠ 0 → ¬IsUnit (p : R) →
    ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N],
      IsAdicComplete (Ideal.span {(p : O)}) (O ⊗[R] N) := by
  intro p _ R O _ _ _ _ _ _ _ hp1 hp2 N _ _ _
  obtain ⟨n, ι, _, q, hq, e, ⟨f⟩⟩ := Module.equiv_free_prod_directSum (R := R) (M := N)
  obtain ⟨E, hE⟩ := exists_pow_smul_directSum_eq_zero q hq e hp2
  have hfree : IsAdicComplete (Ideal.span {(p : O)}) (O ⊗[R] (Fin n →₀ R)) :=
    isAdicComplete_of_linearEquiv
      ((Finsupp.linearEquivFunOnFinite O O (Fin n)).symm.trans
        (TensorProduct.finsuppScalarRight R O O (Fin n)).symm)
      (isAdicComplete_fin_pi inferInstance n)
  have htors : IsAdicComplete (Ideal.span {(p : O)})
      (O ⊗[R] DirectSum ι (fun i => R ⧸ Submodule.span R {q i ^ e i})) :=
    isAdicComplete_of_pow_smul_eq_zero E (pow_natCast_smul_tensor_eq_zero p E hE)
  exact isAdicComplete_of_linearEquiv
    ((TensorProduct.prodRight R O O _ _).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl O O) f).symm)
    (isAdicComplete_prod hfree htors)
end GlobalTheory.CompanionTheory.TensorComplete
