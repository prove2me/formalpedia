-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.TNorm.uOf_mul_mem_zSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:46.053643+00:00
-- url     : https://prove2.me/submissions/0ce8c4fd-70cb-42a7-b569-2819c58a46d1

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
import Theorems.hex_cf.hex_bd.Thm_GlobalTheory_CompanionTheory_LocVan_TNorm_exists_conj
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_ninv
import Theorems.hex_d4.hex_0a.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_nmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.TNorm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan.TNorm
theorem _root_.solution {T : Subgroup (GL (Fin n) ℂ)} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
    (hW : W₁ ≤ W₂)
    (hconj : ∀ t ∈ T, ∀ X ∈ nilrad W₁ W₂, t.val * X * (t⁻¹ : GL (Fin n) ℂ).val ∈ nilrad W₁ W₂)
    (U : Set (GL (Fin n) ℂ)) (X : nilrad W₁ W₂) (x : GL (Fin n) ℂ) :
    uOf X * x ∈ zSet T W₁ W₂ U ↔ x ∈ zSet T W₁ W₂ U := by
  have fwd : ∀ (X : nilrad W₁ W₂) (x : GL (Fin n) ℂ), x ∈ zSet T W₁ W₂ U →
      uOf X * x ∈ zSet T W₁ W₂ U := by
    rintro X _ ⟨t, ht, Y, c, hc, rfl⟩
    obtain ⟨X', hX'⟩ := exists_conj hconj (T.inv_mem ht) X
    refine ⟨t, ht, nmul hW X' Y, c, hc, ?_⟩
    rw [uOf_nmul, hX', inv_inv]
    group
  refine ⟨fun h => ?_, fwd X x⟩
  have := fwd (ninv hW X) _ h
  rwa [uOf_ninv, inv_mul_cancel_left] at this
end GlobalTheory.CompanionTheory.LocVan.TNorm
