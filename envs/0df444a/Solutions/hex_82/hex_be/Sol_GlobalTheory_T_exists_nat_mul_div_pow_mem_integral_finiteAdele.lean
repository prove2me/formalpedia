-- Prove2me | solution 1 for GlobalTheory.T.exists_nat_mul_div_pow_mem_integral_finiteAdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:41:05.336481+00:00
-- url     : https://prove2.me/submissions/7d457e83-b1fa-486c-a1fa-6d0f9ce9effb

import Mathlib
import Definitions.hex_d6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatMulDivPowMemIntegralFiniteAdele
import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatMulDivPowMemIntegralFiniteAdeleStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_DivInt_exists_nat_mul_div_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (w : HeightOneSpectrum (𝓞 F)) (z : AfE F E), (∀ w', w' ≠ w → prV (E := E) w' z = 0) → ∀ (ℓ : ℕ), ((ℓ : ℕ) : 𝓞 F) ∉ w.asIdeal → ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, (((D : E) / (ℓ : E) ^ n) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * z ∈ RInt F E := by
  first | exact @GlobalTheory.DivInt.exists_nat_mul_div_pow_mem | exact GlobalTheory.DivInt.exists_nat_mul_div_pow_mem | (intros; apply GlobalTheory.DivInt.exists_nat_mul_div_pow_mem <;> assumption)
end _root_.GlobalTheory.T
