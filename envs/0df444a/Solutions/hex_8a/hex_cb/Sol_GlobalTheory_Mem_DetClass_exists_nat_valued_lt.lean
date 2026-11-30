-- Prove2me | solution 1 for GlobalTheory.Mem.DetClass.exists_nat_valued_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:07:43.063539+00:00
-- url     : https://prove2.me/submissions/87556334-f85d-4faa-a8c4-f30bd08d605d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.DetClass
theorem _root_.solution (P : HeightOneSpectrum (𝓞 L)) {γ : WithZero (Multiplicative ℤ)} (hγ : γ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ Valued.v (N : P.adicCompletion L) < γ := by
  have h1 : Valued.v ((Ideal.absNorm P.asIdeal : ℕ) : P.adicCompletion L) < 1 := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) P _).2 (Ideal.absNorm_mem P.asIdeal)
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
    have e : ((algebraMap (𝓞 L) L (Ideal.absNorm P.asIdeal : ℕ) : L) : P.adicCompletion L) =
        ((Ideal.absNorm P.asIdeal : ℕ) : P.adicCompletion L) := by
      rw [map_natCast]
      exact map_natCast (algebraMap L (P.adicCompletion L)) _
    exact e ▸ h
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h1 (Units.mk0 γ hγ)
  refine ⟨Ideal.absNorm P.asIdeal ^ n, pow_pos (Nat.pos_of_ne_zero ?_) _, ?_⟩
  · exact fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  · rw [Nat.cast_pow, map_pow]; exact hn
end GlobalTheory.Mem.DetClass
