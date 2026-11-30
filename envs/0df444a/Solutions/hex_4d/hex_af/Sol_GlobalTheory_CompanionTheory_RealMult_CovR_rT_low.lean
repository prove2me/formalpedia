-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.CovR.rT_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:17:26.573417+00:00
-- url     : https://prove2.me/submissions/881ca9ec-c55a-4123-a706-7f07a58d276b

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_tmul_mem_FW
import Theorems.hex_ea.hex_2e.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_FW_map
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
namespace GlobalTheory.CompanionTheory.RealMult.CovR
theorem _root_.solution (Fil : ℕ → Submodule ℂ Z) (T : Module.End ℂ Z) (h : ∀ l, ∀ z ∈ Fil (l + 1), T z ∈ Fil l)
    (h0 : ∀ z ∈ Fil 0, T z = 0) (k : ℕ) :
    ∀ t ∈ FW Fil (k + 1), (T.rTensor Z : Module.End ℂ (Z ⊗[ℂ] Z)) t ∈ FW Fil k :=
  FW_map Fil _ _ _ fun k₁ k₂ z w hz hw hk => by
    rw [LinearMap.rTensor_tmul]
    cases k₁ with
    | zero => rw [h0 z hz, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | succ k₁ => exact tmul_mem_FW Fil (h _ _ hz) hw (by omega)
end GlobalTheory.CompanionTheory.RealMult.CovR
