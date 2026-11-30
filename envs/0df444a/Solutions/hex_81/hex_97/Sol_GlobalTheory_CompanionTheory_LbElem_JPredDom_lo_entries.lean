-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.JPredDom.lo_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:55:14.035647+00:00
-- url     : https://prove2.me/submissions/939f6dea-cd5b-421c-970b-3bcdc0df36e2

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_31.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermEqOneOfMonomialMem
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupBasisNhds
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Theorems.hex_12.hex_47.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_entry_diag_mul
import Theorems.hex_50.hex_61.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_diag_ne_zero
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_inv_diag
import Theorems.hex_27.hex_01.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_pow_diag
import Theorems.hex_9d.hex_a4.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_conj_lo
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial GlobalTheory.CompanionTheory.LbElem.MonomialInJ GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.JPredDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.JPredDom
theorem _root_.solution {N : ℕ} {t n : GL (Fin N) k} {d : Fin N → k}
    (ht : (t : Matrix (Fin N) (Fin N) k) = Matrix.diagonal d)
    (h0 : ∀ i j : Fin N, i < j → (n : Matrix (Fin N) (Fin N) k) i j = 0)
    (h1 : ∀ i : Fin N, (n : Matrix (Fin N) (Fin N) k) i i = 1) (r : ℕ) :
    (∀ i j : Fin N, i < j → (((t ^ r)⁻¹ * n * t ^ r : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j = 0) ∧
    (∀ i : Fin N, (((t ^ r)⁻¹ * n * t ^ r : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i i = 1) ∧
    ∀ i j : Fin N, valuation k ((((t ^ r)⁻¹ * n * t ^ r : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j) =
      (valuation k (d j) / valuation k (d i)) ^ r * valuation k ((n : Matrix (Fin N) (Fin N) k) i j) := by
  have hp := val_pow_diag ht r
  have hq := val_inv_diag hp
  have he := entry_diag_mul n hq hp
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [he, h0 i j hij, mul_zero, zero_mul]
  · rw [he, h1, mul_one]
    exact inv_mul_cancel₀ (pow_ne_zero _ (diag_ne_zero ht i))
  · rw [he]
    exact val_conj_lo _ _ _ r
end GlobalTheory.CompanionTheory.LbElem.JPredDom
