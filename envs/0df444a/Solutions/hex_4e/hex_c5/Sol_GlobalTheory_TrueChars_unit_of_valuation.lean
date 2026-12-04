-- Prove2me | solution 1 for GlobalTheory.TrueChars.unit_of_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:07.811152+00:00
-- url     : https://prove2.me/submissions/db1ee21c-c373-4295-b940-8c3cc2c89628

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TrueChars
theorem _root_.solution {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {x : E}
    (hx : w.valuation E x = 1) : IntAt w x ∧ redP w x ≠ 0 := by
  obtain ⟨n, ⟨d, hd⟩, h⟩ := w.exists_primeCompl_mul_eq_of_integer x hx.le
  have hd' : d ∉ w.asIdeal := hd
  have h' : algebraMap (𝓞 E) E d * x = algebraMap (𝓞 E) E n := by rw [mul_comm]; exact h
  refine ⟨⟨n, d, hd', h'⟩, fun h0 => ?_⟩
  have h1 := reduction_spec w hd' h'
  rw [h0, mul_zero] at h1
  have h2 : w.valuation E (algebraMap (𝓞 E) E n) = 1 := by
    rw [← h', map_mul, hx, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hd', one_mul]
  exact (HeightOneSpectrum.valuation_eq_one_iff_notMem w).1 h2 (Ideal.Quotient.eq_zero_iff_mem.1 h1.symm)
end GlobalTheory.TrueChars
