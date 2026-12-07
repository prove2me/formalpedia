-- Prove2me | solution 1 for GlobalTheory.T.vanish_transfer_of_vanish_over_algebraicClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:49.551591+00:00
-- url     : https://prove2.me/submissions/2e171bb1-9daa-4ace-969b-fe664e923a2f

import Mathlib
import Definitions.hex_36.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosure
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_80.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosureStatement
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_vanish_transfer_of_algClosure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F σ : Type) [Field F] [Finite σ] (J : Ideal (MvPolynomial σ F)) (f : MvPolynomial σ F), (∀ x : σ → AlgebraicClosure F, (∀ g ∈ J, aeval x g = 0) → aeval x f = 0) → ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (x : σ → Ω), (∀ g ∈ J, aeval x g = 0) → aeval x f = 0 := by
  first | exact @GlobalTheory.vanish_transfer_of_algClosure | exact GlobalTheory.vanish_transfer_of_algClosure | (intros; apply GlobalTheory.vanish_transfer_of_algClosure <;> assumption)
end _root_.GlobalTheory.T
