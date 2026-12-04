-- Prove2me | solution 1 for Formalism.L2.Ker.primary_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:44:52.337281+00:00
-- url     : https://prove2.me/submissions/1d652b48-a203-42bd-8c85-48a0d9a0ffbb

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (c : 𝓞 E) (hc : c ≠ 0) :
    ∃ k : ℕ, ∀ r ∈ Q.asIdeal ^ k, ∃ s, s ∉ Q.asIdeal ∧ c ∣ s * r := by
  have hI : Ideal.span {c} ≠ (0 : Ideal (𝓞 E)) := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hc
  have hQ : ¬ IsUnit Q.asIdeal := by
    rw [Ideal.isUnit_iff]; exact Q.isPrime.ne_top
  obtain ⟨J, hJ, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hQ hI).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity Q.asIdeal (Ideal.span {c}), fun r hr => ?_⟩
  rw [Ideal.dvd_iff_le] at hnd
  obtain ⟨s, hsJ, hsQ⟩ := SetLike.not_le_iff_exists.1 hnd
  refine ⟨s, hsQ, ?_⟩
  rw [← Ideal.mem_span_singleton, hJ, mul_comm s r]
  exact Ideal.mul_mem_mul hr hsJ
end Formalism.L2.Ker
