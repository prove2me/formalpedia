-- Prove2me | solution 1 for GlobalTheory.EtaProduct.val_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:41.072191+00:00
-- url     : https://prove2.me/submissions/c083b8dc-9129-47b3-91dc-357dab0cadea

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_77.hex_f3.Thm_Formalism_FrobeniusOrbits_Eta_card_gal
import Theorems.hex_af.hex_9e.Thm_Formalism_FrobeniusOrbits_SplitK_card_gal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
open GlobalTheory.Mem.Chr
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation3 "K⁺" => maximalRealSubfield K
namespace GlobalTheory.EtaProduct
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (v : HeightOneSpectrum (𝓞 K⁺))
    (hwv : w.under (𝓞 K⁺) = v)
    (h : (Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 2 ∨
      ((Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 1 ∧ v.asIdeal.inertiaDegIn (𝓞 K) = 2))
    (x : K⁺) : v.valuation K⁺ x = w.valuation K (algebraMap K⁺ K x) := by
  subst hwv
  have := w.isPrime
  have := (w.under (𝓞 K⁺)).isPrime
  have hl : w.asIdeal.LiesOver (w.under (𝓞 K⁺)).asIdeal := ⟨rfl⟩
  have hf := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (w.under (𝓞 K⁺)).asIdeal (𝓞 K) (K ≃ₐ[K⁺] K)
  rw [Eta.card_gal] at hf
  have he : (w.under (𝓞 K⁺)).asIdeal.ramificationIdxIn (𝓞 K) = 1 := by
    rcases h with h | ⟨h, h'⟩
    · rw [h] at hf
      exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left two_pos (hf.trans (mul_one 2).symm))
    · rw [h, h'] at hf
      omega
  rw [← HeightOneSpectrum.valuation_liesOver K (w.under (𝓞 K⁺)) w x,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 K⁺)).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (w.under (𝓞 K⁺)).asIdeal w.asIdeal (K ≃ₐ[K⁺] K),
    he, pow_one]
end GlobalTheory.EtaProduct
