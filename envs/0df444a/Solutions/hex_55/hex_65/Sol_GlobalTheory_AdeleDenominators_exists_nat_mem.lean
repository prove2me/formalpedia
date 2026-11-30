-- Prove2me | solution 1 for GlobalTheory.AdeleDenominators.exists_nat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:42.173019+00:00
-- url     : https://prove2.me/submissions/2f7c5efe-6969-463a-a6d0-699d5ea352a6

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.AdeleDenominators
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.AdeleDenominators
theorem _root_.solution (I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (hI : I ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n : E) ∈ I := by
  obtain ⟨α, hα, hαI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  have hn : Ideal.absNorm (Ideal.span {α}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hα
  refine ⟨_, Nat.pos_of_ne_zero hn, ?_⟩
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {α}))
  have : ((Ideal.absNorm (Ideal.span {α}) : ℕ) : E) = β • algebraMap (𝓞 E) E α := by
    rw [Algebra.smul_def, ← map_mul, hβ, map_natCast]
  rw [this]
  exact Submodule.smul_mem (I : Submodule (𝓞 E) E) β hαI
end GlobalTheory.AdeleDenominators
