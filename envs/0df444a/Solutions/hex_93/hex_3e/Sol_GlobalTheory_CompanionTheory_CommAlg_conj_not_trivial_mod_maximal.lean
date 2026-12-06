-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CommAlg.conj_not_trivial_mod_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:41.689064+00:00
-- url     : https://prove2.me/submissions/83b114be-fce0-45b5-af2c-4dd0649c4577

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_27.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConj
import Theorems.hex_cb.hex_c3.Thm_PositivityTheory_Xgf_exists_not_mem_sub_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg
namespace GlobalTheory.CompanionTheory.CommAlg
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ m : Ideal (𝓞 E), m.IsMaximal → ∃ a : 𝓞 E, a - bar a ∉ m :=
  PositivityTheory.Xgf.exists_not_mem_sub_conj
end GlobalTheory.CompanionTheory.CommAlg
