-- Prove2me | solution 1 for Formalism.ExponentWindows.forward_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:07:46.599776+00:00
-- url     : https://prove2.me/submissions/d923bf12-9fa4-4cb9-963c-ab154ae80eab

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_79.hex_57.Thm_Formalism_ExponentWindows_levelCond_of_C_smul
import Theorems.hex_96.hex_ef.Thm_Formalism_ExponentWindows_levelCond_add_const
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} {ell r : ℕ} {p : ℕ → PowerSeries O}
    {H b : ℕ → ℕ} {kind : ℕ → Kind} {V : ℕ → Submodule O (Fin r → O)}
    {s₁ : ℕ} (hs₁ : s₁ < ell) (hnd : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.down)
    {y : Fin r → PowerSeries O} (hII : II ϖ p H b kind V ell y)
    (hlift : ∀ (d : Fin r → O) (k : ℕ), LevelCond ϖ (p s₁) (H s₁) (b s₁) (kind s₁) (V s₁)
      (PowerSeries.C (ϖ ^ k) • y - abelian₂ p H ell • cst d) →
        b s₁ = 0 ∨ ∃ lam : Fin r → O, d - ϖ ^ k • lam ∈ V s₁) :
    ∃ (lam : Fin r → O) (ν : Fin r → PowerSeries O), NN ϖ p H b kind V ell ν ∧
      y = abelian₂ p H ell • cst lam + ν := by
  obtain ⟨d, k, h₁⟩ := hII s₁ hs₁
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin r → O, b s₁ = 0 ∨ d - ϖ ^ k • lam ∈ V s₁ := by
    rcases hlift d k h₁ with h | ⟨lam, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨lam, Or.inr h⟩]
  refine ⟨lam, y - abelian₂ p H ell • cst lam, ?_, by abel⟩
  intro s hs
  have key : ∀ (d' : Fin r → O) (k' : ℕ), LevelCond ϖ (p s) (H s) (b s) (kind s) (V s)
      (PowerSeries.C (ϖ ^ k') • y - abelian₂ p H ell • cst d') →
      (kind s ≠ Kind.down ∨ d' - ϖ ^ k' • lam ∈ V s ∨ b s = 0) →
      LevelCond ϖ (p s) (H s) (b s) (kind s) (V s) (y - abelian₂ p H ell • cst lam) := by
    intro d' k' h' hv
    apply levelCond_of_C_smul k'
    have e : PowerSeries.C (ϖ ^ k') • (y - abelian₂ p H ell • cst lam) =
        (PowerSeries.C (ϖ ^ k') • y - abelian₂ p H ell • cst d') +
          (p s ^ H s * ∏ t ∈ (Finset.range ell).erase s, p t ^ H t) • cst (d' - ϖ ^ k' • lam) := by
      have hL := Finset.mul_prod_erase (Finset.range ell) (fun t => p t ^ H t)
        (Finset.mem_range.2 hs)
      rw [hL]
      funext i
      simp [cst, Pi.smul_apply, smul_eq_mul, abelian₂]
      ring
    rw [e]
    exact levelCond_add_const _ hv h'
  by_cases hss : s = s₁
  · subst hss
    exact key d k h₁ (Or.inr hlam.symm)
  · obtain ⟨d', k', h'⟩ := hII s hs
    exact key d' k' h' (Or.inl (hnd s hs hss))
end Formalism.ExponentWindows
