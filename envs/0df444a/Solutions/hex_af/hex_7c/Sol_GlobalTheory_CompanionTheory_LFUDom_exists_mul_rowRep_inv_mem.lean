-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.exists_mul_rowRep_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:27.997687+00:00
-- url     : https://prove2.me/submissions/f9667902-c7ed-4dca-9d6a-8076577a9010

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
import Theorems.hex_76.hex_3c.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_mul
import Theorems.hex_2c.hex_87.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_inv
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_antiTrGL
import Theorems.hex_3c.hex_f7.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTr_entries_mem
import Theorems.hex_de.hex_6f.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_mem_integralGL
import Theorems.hex_ec.hex_ba.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_rowRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (g : GL (Fin 2) F)
    (hg : ∀ a b, (g : Matrix (Fin 2) (Fin 2) F) a b ∈ 𝒪[F]) :
    ∃ (i j : ℕ) (c : Fin j → 𝓀[F]), g * (rowRep i j c)⁻¹ ∈ integralGL F 2 := by
  obtain ⟨l, c, hc⟩ := exists_normalGL (g := antiTrGL g) (fun a b => antiTr_entries_mem hg a b)
  have h1 : (normalGL F l c)⁻¹ * antiTrGL g ∈ integralGL F 2 := QuotientGroup.eq.1 hc
  refine ⟨l 1, l 0, c ⟨(0, 1), by decide⟩, ?_⟩
  have h2 : antiTrGL (g * (rowRep (l 1) (l 0) (c ⟨(0, 1), by decide⟩))⁻¹) ∈ integralGL F 2 := by
    rw [antiTrGL_mul, antiTrGL_inv, antiTrGL_rowRep]
    exact h1
  have h3 := antiTrGL_mem_integralGL h2
  rwa [antiTrGL_antiTrGL] at h3
end GlobalTheory.CompanionTheory.LFUDom
