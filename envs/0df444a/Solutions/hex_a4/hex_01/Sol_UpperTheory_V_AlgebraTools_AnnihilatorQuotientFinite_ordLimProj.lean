-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:50:20.395067+00:00
-- url     : https://prove2.me/submissions/19ba2b9f-4da6-42de-95bf-58d32c46464e

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_61.hex_23.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNatLin
import Theorems.hex_3b.hex_c5.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFinLen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}, OrdAdm M I → ∀ (U : Module.End R M), ∃ e : Module.End R M, ∀ k : ℕ, ∃ (Uk ek : Module.End R (M ⧸ (I ^ k • ⊤ : Submodule R M))) (n : ℕ), (∀ x, Uk (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U x)) ∧ IsOrdProj ⊥ Uk ek ∧ (∀ y, (Uk ^ n) (y - ek y) = 0) ∧ ∀ x, ek (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
  intro R _ M _ _ I h U
  haveI := h.complete
  let Uk : ∀ k : ℕ, Module.End R (M ⧸ (I ^ k • ⊤ : Submodule R M)) := fun k =>
    Submodule.mapQ _ _ U fun x hx => map_mem_smul_top U _ hx
  choose ek n h1 h2 using fun k => UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFinLen (h.finLen k) (Uk k)
  have hc : ∀ {m n : ℕ} (hle : m ≤ n), Submodule.factorPow I M hle ∘ₗ (ek n ∘ₗ Submodule.mkQ _) = ek m ∘ₗ Submodule.mkQ _ := by
    intro m n hle
    rw [← LinearMap.comp_assoc, UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin (h1 n ⊥) (h1 m ⊥) (Submodule.factorPow I M hle)
      (fun x => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)]
    rfl
  exact ⟨IsAdicComplete.lift I _ hc, fun k => ⟨Uk k, ek k, n k, fun x => rfl, h1 k ⊥, h2 k,
    fun x => (IsAdicComplete.mk_lift I hc k x).symm⟩⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
