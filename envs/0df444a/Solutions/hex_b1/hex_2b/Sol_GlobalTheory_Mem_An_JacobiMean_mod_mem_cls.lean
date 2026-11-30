-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.mod_mem_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:10:49.185242+00:00
-- url     : https://prove2.me/submissions/3a21835f-ca26-454e-8f0e-f8937e6194e5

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
theorem _root_.solution {m₀ s a₀ p : ℕ} (hM : 0 < m₀ * s) (h1 : p ≡ a₀ [MOD m₀]) (h2 : Nat.Coprime p s) :
    p % (m₀ * s) ∈ cls m₀ s a₀ := by
  unfold cls
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ hM, ((Nat.mod_modEq p (m₀ * s)).of_mul_right s).trans h1, ?_⟩
  have := ((Nat.mod_modEq p (m₀ * s)).of_mul_left m₀).gcd_eq
  unfold Nat.Coprime at h2 ⊢
  rw [this, h2]
end GlobalTheory.Mem.An.JacobiMean
