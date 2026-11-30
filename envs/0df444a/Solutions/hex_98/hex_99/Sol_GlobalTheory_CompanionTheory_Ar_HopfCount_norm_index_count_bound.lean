-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.norm_index_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:17.214841+00:00
-- url     : https://prove2.me/submissions/db0b5bed-8e0c-43a7-aa35-8bc82536708f

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Theorems.hex_a9.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_stepP
import Theorems.hex_a3.hex_b7.Thm_GlobalTheory_CartierDual_comul_eq_iff
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (n : ℕ) :
    ∀ (A : Type) [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A],
      Module.finrank k A = n →
      ∀ (P : Submodule k A) (W : Submodule k (A →ₗ[k] k)),
      (∀ f ∈ P, Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) →
      (∀ v ∈ W, ∀ f g : A, v (f * g) = v f * Coalgebra.counit (R := k) g + Coalgebra.counit (R := k) f * v g) →
      (∀ v ∈ W, ∀ f ∈ P, v f = 0) →
      p ^ (Module.finrank k P + Module.finrank k W) ∣ Module.finrank k A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hn P W hP hW hPW
  have IH : ∀ (B : Type) [CommRing B] [HopfAlgebra k B] [Coalgebra.IsCocomm k B] [Module.Finite k B],
      Module.finrank k B < Module.finrank k A →
      ∀ (P : Submodule k B) (W : Submodule k (B →ₗ[k] k)),
      (∀ f ∈ P, Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] f) →
      (∀ v ∈ W, ∀ f g : B, v (f * g) = v f * Coalgebra.counit (R := k) g + Coalgebra.counit (R := k) f * v g) →
      (∀ v ∈ W, ∀ f ∈ P, v f = 0) →
      p ^ (Module.finrank k P + Module.finrank k W) ∣ Module.finrank k B := by
    intro B _ _ _ _ hB
    exact ih _ (hn ▸ hB) B rfl
  by_cases hP0 : P = ⊥
  · by_cases hW0 : W = ⊥
    · simp [hP0, hW0]
    ·
      let e : (A →ₗ[k] k) ≃ₗ[k] GlobalTheory.CartierDual k A := (GlobalTheory.CartierDual.toDual k A).symm
      have hd : Module.finrank k (GlobalTheory.CartierDual k A) = Module.finrank k A := by
        rw [LinearEquiv.finrank_eq (GlobalTheory.CartierDual.toDual k A)]
        exact Subspace.dual_finrank_eq
      let P' : Submodule k (GlobalTheory.CartierDual k A) := W.map e.toLinearMap
      have hfin : Module.finrank k P' = Module.finrank k W :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective e.toLinearMap e.injective W)).symm
      have hP'0 : P' ≠ ⊥ := by
        intro h
        exact hW0 (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
          (h.trans (Submodule.map_bot _).symm))
      have := stepP k p (GlobalTheory.CartierDual k A) (fun B _ _ _ _ hB => IH B (hd ▸ hB)) P' ⊥ hP'0 ?_
        (by simp) (by simp)
      · rw [hP0]
        simpa [hfin, hd, add_comm] using this
      · rintro _ ⟨v, hv, rfl⟩
        rw [GlobalTheory.CartierDual.comul_eq_iff]
        intro a b
        have := hW v hv a b
        have he : ∀ a, (e v).ofConv a = v a := fun _ => rfl
        simpa [GlobalTheory.CartierDual.one_apply, he] using this.symm
  · exact stepP k p A IH P W hP0 hP hW hPW
end GlobalTheory.CompanionTheory.Ar.HopfCount
