-- Prove2me | solution 1 for CrystallineSemistableComparison.IterG.omMor_pull_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:54.395431+00:00
-- url     : https://prove2.me/submissions/a1c0c621-0a12-47d7-accd-cb9e93a858de

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.IterG
namespace CrystallineSemistableComparison.IterG
theorem _root_.solution {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R} (mm : GlobalTheory.LogCris.Mor L L' σ)
    {Λ : Type} [CommRing Λ] {c : Λ →+* b.R} {c' : Λ →+* b'.R} (σ₀ σ₁ : Λ →+* Λ) (h₀ : ∀ a, σ (c a) = c' (σ₀ a))
    (h₁ : ∀ a, σ (c a) = c' (σ₁ a)) (j : ℕ) (x : CH.H (B.OM L c) j) :
    (B.omMor (c := c) (c' := c') mm σ₀ h₀).pull j x = (B.omMor (c := c) (c' := c') mm σ₁ h₁).pull j x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl
end CrystallineSemistableComparison.IterG
