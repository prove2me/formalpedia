-- Prove2me | solution 1 for GlobalTheory.MaxCusp.forall_fj_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:55:11.665915+00:00
-- url     : https://prove2.me/submissions/0b9ed1d1-2bce-4e05-b1d5-5172bf0082b6

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_d8.hex_66.Thm_GlobalTheory_MaxCusp_herm_comb_self
import Theorems.hex_4e.hex_59.Thm_GlobalTheory_MaxCusp_exists_isMaximal_mem_span
import Theorems.hex_e9.hex_4f.Thm_GlobalTheory_MaxCusp_fj_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P)
  (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
    Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
include hP hχ
namespace GlobalTheory.MaxCusp
theorem _root_.solution (S : Set (X.Ψ → ℝ)) :
    (∀ ξ, X.IsIso ξ → ∀ ν ∈ S, ∀ x ∈ X.dom, X.fj la ξ ν P x = 0) ↔
      ∀ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u →
        ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
          (∃ a : Fin d → E, ∑ i, a i • u i ∈ X.Λ ∧ ∑ i, a i • u i ≠ 0 ∧
            (fun τ => (chiAt X.toData χ (embC X.toData a) τ).re) ∈ S) →
          ∀ x ∈ X.dom, fz X.toData u X.g χ P x = 0 := by
  constructor
  · rintro h d u hu χ h1 h2 ⟨a, ha, ha0, hS⟩
    exact (fj_eq_zero_iff X la P hP hχ hu.1.1 hu.2.1 ha _).1
      (h _ ⟨ha, herm_comb_self hu.1.1 a, ha0⟩ _ hS) χ h1 h2 fun _ => rfl
  · intro h ξ hξ ν hν
    obtain ⟨d, u, hu, hm⟩ := exists_isMaximal_mem_span X.toData hξ.2.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hm
    exact (fj_eq_zero_iff X la P hP hχ hu.1.1 hu.2.1 hξ.1 ν).2 fun χ h1 h2 h3 =>
      h d u hu χ h1 h2 ⟨a, hξ.1, hξ.2.2, by rw [funext h3]; exact hν⟩
end GlobalTheory.MaxCusp
