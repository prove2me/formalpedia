-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.norm_absNorm_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:28:28.232784+00:00
-- url     : https://prove2.me/submissions/cbc36cb9-f514-4bfa-aa6b-94cdaa516d7a

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_4e.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_exists_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution (J : Ideal (𝓞 K)) (hJ : Ideal.absNorm J ≠ 0) {j s : 𝓞 K} (hj : j ∈ J)
    (e : j + s * ((p : ℕ) : 𝓞 K) = 1) : ‖((Ideal.absNorm J : ℕ) : ℂ_[p])‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) (not_lt.1 fun h => ?_)
  obtain ⟨x, hx0, hx⟩ := exists_quot J hJ p.2 ((norm_natCast_lt_one_iff _).1 h)
  apply hx0
  have hj0 : (j : 𝓞 K ⧸ J) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hj
  have e' := congrArg (Ideal.Quotient.mk J) e
  rw [map_add, map_mul, map_one] at e'
  calc x = (Ideal.Quotient.mk J j + Ideal.Quotient.mk J s * Ideal.Quotient.mk J ((p : ℕ) : 𝓞 K)) * x := by
          rw [e', one_mul]
    _ = 0 := by
          rw [show Ideal.Quotient.mk J j = (j : 𝓞 K ⧸ J) from rfl, hj0, zero_add, mul_assoc, map_natCast, hx,
            mul_zero]
end GlobalTheory.CompanionTheory.Ar.Br.Dd
