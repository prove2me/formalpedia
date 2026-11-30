-- Prove2me | solution 1 for GlobalTheory.EtaProduct.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:45.010893+00:00
-- url     : https://prove2.me/submissions/0178c2d4-6c5d-454e-bb02-15ce9f2eb400

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl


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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 K), w'.under (𝓞 K⁺) = w.under (𝓞 K⁺) ∧
      (∀ x : K, w.valuation K (IsCMField.complexConj K x) = w'.valuation K x) ∧
      ∀ w'' : HeightOneSpectrum (𝓞 K), w''.under (𝓞 K⁺) = w.under (𝓞 K⁺) → w'' = w ∨ w'' = w' := by
  have key := under_eq_iff_conjPl (IsCMField.complexConj K)
    (Algebra.IsQuadraticExtension.finrank_eq_two _ _) (IsCMField.complexConj_ne_one K) w
  obtain ⟨w', h, hu⟩ := existsUnique_conjPl (IsCMField.complexConj K).toRingEquiv w
  refine ⟨w', (key w').mpr (Or.inr h), fun x => ?_, fun w'' h'' => ((key w'').mp h'').imp id (hu w'')⟩
  rw [← h (IsCMField.complexConj K x)]
  exact congrArg _ (IsCMField.complexConj_apply_apply K x)
end GlobalTheory.EtaProduct
