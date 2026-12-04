-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.FiltTop.mem_nO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:31.404143+00:00
-- url     : https://prove2.me/submissions/e21d0815-5584-4dc7-8f08-9ae211b49ce5

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
import Theorems.hex_57.hex_dc.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_mem_KO_of_int
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.FiltTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.FiltTop
theorem _root_.solution {g : GL (Fin n) k} (hg : g ∈ unipB k (Fin n))
    (h1 : ∀ i j, valuation k ((g : Matrix (Fin n) (Fin n) k) i j) ≤ 1)
    (h2 : ∀ i j, valuation k (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤ 1) :
    g ∈ nO k n := by
  refine ⟨mem_iwahori.2 ⟨mem_KO_of_int h1 h2, fun i j hji => ?_⟩, hg⟩
  rw [((mem_unipB k).1 hg).1 i j hji, map_zero]
  exact zero_lt_one
end GlobalTheory.CompanionTheory.IwJac.FiltTop
