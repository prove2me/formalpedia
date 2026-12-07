-- Prove2me | solution 1 for GlobalTheory.IndLineGL.nonempty_cell_midIncl_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:43.700364+00:00
-- url     : https://prove2.me/submissions/7d472f44-3922-43cc-b864-2ba5053d0341

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
import Theorems.hex_9d.hex_d9.Thm_GlobalTheory_IndLineGL_nonempty_midCol_equiv
import Theorems.hex_57.hex_bf.Thm_GlobalTheory_IndLineGL_midCol_nhds
import Theorems.hex_0c.hex_1e.Thm_GlobalTheory_IndLineGL_isSmoothChar_relDeltaHalf
import Theorems.hex_f8.hex_6c.Thm_GlobalTheory_IndLineGL_isSmooth_relJac_swap
import Theorems.hex_2d.hex_7c.Thm_GlobalTheory_IndLineGL_jacquet_detPair_eq_smul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_db.hex_55.Thm_GlobalTheory_IndLineGL_isSmooth_detPair
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
namespace GlobalTheory.IndLineGL
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ), IsSmoothChar α₀ → IsSmoothChar β₀ →
    ∀ (b : SizeMatrix (Two (Fin a) (Fin a')) fun j : Fin 3 => Fin (blk3 m j))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin a) (Fin a') i) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (blk3 m j)),
    Nonempty (Representation.Equiv ((cellFunctor f g (detPair k a a' α₀ β₀)).comp (midIncl k m))
      (parInd (g 1) (colRep f (detPair k a a' α₀ β₀) 1))) := by
  intro k _ _ _ _ a a' m α₀ β₀ hα hβ b f g
  exact nonempty_midCol_equiv (c := fun j i => Fin (b.1 i j)) (g := g)
    (ρ := (relJac f (detPair k a a' α₀ β₀)).comp (swapBlocks k _))
    (midCol_nhds g _ (isSmooth_relJac_swap f (isSmooth_detPair a a' hα hβ)) _
      (jacquet_detPair_eq_smul a a' α₀ β₀ _) (isSmoothChar_relDeltaHalf _))
end GlobalTheory.IndLineGL
