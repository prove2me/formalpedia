-- Prove2me | solution 1 for GlobalTheory.BlockTop.glue_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:20:25.646959+00:00
-- url     : https://prove2.me/submissions/0a0ce645-f277-4f2e-bbdf-aa5adda9c9d9

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdBlockSymbolDetPow
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.BlockTop
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
theorem solution : Function.Injective (glue (ι := ι) (γ := γ)) := by
  have hinj : ∀ τ : ι, Function.Injective (GlobalTheory.BlockTop.emb (γ := γ) τ) := by
    intro τ a b h
    simp only [GlobalTheory.BlockTop.emb, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.2
  have key : ∀ (D : ι → (γ × γ →₀ ℕ)) (τ : ι) (v : γ × γ),
      GlobalTheory.BlockTop.glue D (GlobalTheory.BlockTop.emb τ v) = D τ v := by
    intro D τ v
    simp only [GlobalTheory.BlockTop.glue, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single τ]
    · exact Finsupp.mapDomain_apply (hinj τ) _ _
    · intro σ _ hσ
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨w, hw⟩
      simp only [GlobalTheory.BlockTop.emb, Prod.mk.injEq] at hw
      exact hσ hw.1.1
    · intro h
      exact absurd (Finset.mem_univ τ) h
  intro D D' h
  funext τ
  ext v
  rw [← key D τ v, ← key D' τ v, h]
