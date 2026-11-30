-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:33.684985+00:00
-- url     : https://prove2.me/submissions/0535a4c2-8c35-49e8-a056-1bd2dfa7f29e

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
import Theorems.hex_0c.hex_3f.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_inv_mem_range
import Theorems.hex_28.hex_f6.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_map_aeval_incl
import Theorems.hex_60.hex_43.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_cMat_succ
import Theorems.hex_38.hex_8e.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_mul_map_res
import Theorems.hex_c2.hex_6e.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_res_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution [FiniteDimensional k E] [IsGalois k E] [Infinite k]
    (σ : E ≃ₐ[k] E) (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ)
    (γ : GL (Fin n) k) (u : GL (Fin n) E)
    (hu : ∃ p : E[X], (u : Matrix (Fin n) (Fin n) E) =
      aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p)
    (hN : normGL σ u = 1) :
    ∃ x : GL (Fin n) E,
      (∃ q : E[X], (x : Matrix (Fin n) (Fin n) E) =
        aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) q) ∧
      u = x⁻¹ * sigmaGL σ x := by
  classical
  have hℓ : σ ^ Module.finrank k E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  set Γ := ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) with hΓ
  let S := (aeval Γ : E[X] →ₐ[E] Matrix (Fin n) (Fin n) E).range
  have hmemS : ∀ {M : Matrix (Fin n) (Fin n) E}, M ∈ S ↔ ∃ p : E[X], M = aeval Γ p := by
    intro M
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
  have hmap : ∀ {M : Matrix (Fin n) (Fin n) E}, M ∈ S → M.map σ ∈ S := by
    intro M hM
    obtain ⟨p, rfl⟩ := hmemS.mp hM
    exact hmemS.mpr ⟨_, map_aeval_incl σ γ p⟩
  have hc : ∀ i, cMat σ u i ∈ S := by
    intro i
    induction i with
    | zero =>
      have : cMat σ u 0 = 1 := by simp [cMat]
      rw [this]
      exact S.one_mem
    | succ i ih =>
      rw [← cMat_succ]
      exact S.mul_mem (hmemS.mpr hu) (hmap ih)
  obtain ⟨s, hs⟩ := exists_res_det_ne_zero σ hgen u
  set X := res σ (Module.finrank k E) u s with hX
  have hXS : X ∈ S := S.sum_mem fun i _ => S.smul_mem (hc i) _
  let Xu : GL (Fin n) E := Matrix.GeneralLinearGroup.mkOfDetNeZero X hs
  have hXu : (Xu : Matrix (Fin n) (Fin n) E) = X := rfl
  have hfun : u * sigmaGL σ Xu = Xu := Units.ext (mul_map_res σ hℓ u hN s)
  refine ⟨Xu⁻¹, ?_, ?_⟩
  · rw [Matrix.coe_units_inv, hXu]
    exact inv_mem_range Γ X (hmemS.mp hXS) hs
  · rw [inv_inv, map_inv]
    exact eq_mul_inv_of_mul_eq hfun
end GlobalTheory.CompanionTheory.CyclicCocycle
