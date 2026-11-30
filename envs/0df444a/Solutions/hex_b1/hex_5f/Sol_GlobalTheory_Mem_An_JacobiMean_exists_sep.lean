-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:32.832286+00:00
-- url     : https://prove2.me/submissions/87dabc37-6da7-4ad7-9120-149b253d61a9

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Theorems.hex_16.hex_76.Thm_GlobalTheory_Mem_An_JacobiMean_exists_sep_of_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
namespace GlobalTheory.Mem.An.JacobiMean
theorem _root_.solution {m₀ s s' : ℕ} (ho : Odd s) (hsq : Squarefree s) (hc : Nat.Coprime s m₀)
    (ho' : Odd s') (hsq' : Squarefree s') (hc' : Nat.Coprime s' m₀) (hne : s ≠ s') :
    ∃ u : ℕ, u ≡ 1 [MOD m₀] ∧ Nat.Coprime u s ∧ Nat.Coprime u s' ∧
      jacobiSym (u : ℤ) s * jacobiSym (u : ℤ) s' = -1 := by
  by_cases h : ∀ p : ℕ, p.Prime → (p ∣ s ↔ p ∣ s')
  · exact absurd ((Nat.Squarefree.ext_iff hsq hsq').2 h) hne
  · push Not at h
    obtain ⟨p, hp, h | h⟩ := h
    · obtain ⟨u, a, b, c, d, e⟩ := exists_sep_of_prime hp h.1 h.2 ho hsq hc
      exact ⟨u, a, b, c, by rw [d, e]; norm_num⟩
    · obtain ⟨u, a, b, c, d, e⟩ := exists_sep_of_prime hp h.2 h.1 ho' hsq' hc'
      exact ⟨u, a, c, b, by rw [d, e]; norm_num⟩
end GlobalTheory.Mem.An.JacobiMean
