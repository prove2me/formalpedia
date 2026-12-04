-- Prove2me | solution 2 for GlobalTheory.BlockTop.glue_emb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:22:47.43706+00:00
-- url     : https://prove2.me/submissions/b7c45077-b009-47cb-a9bd-9ccb4bffc178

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
theorem solution (D : ι → (γ × γ →₀ ℕ)) (τ : ι) (v : γ × γ) : glue D (emb τ v) = D τ v := by
  have hinj : ∀ τ : ι, Function.Injective (GlobalTheory.BlockTop.emb (γ := γ) τ) := by
    intro τ a b h
    simp only [GlobalTheory.BlockTop.emb, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.2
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
