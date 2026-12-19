-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.DenP.val_ordCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T14:06:40.797905+00:00
-- url     : https://prove2.me/submissions/d33d3ce9-53bc-472b-ac28-d3159aa78e80

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Theorems.hex_fc.hex_9e.Thm_GlobalTheory_HilbertThetaSeries_DenP_val_nat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_db.hex_76.Thm_GlobalTheory_BXOf_val_nat
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_NormSum_RepAt_val_nat
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DenP
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.DenP
theorem _root_.solution {p : ℕ} (n : ℕ) {w : HeightOneSpectrum (𝓞 F)} (hp : ((p : ℕ) : 𝓞 F) ∉ w.asIdeal) :
    w.valuation F ((n / p ^ n.factorization p : ℕ) : F) = w.valuation F (n : F) := by
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, val_nat w p, HeightOneSpectrum.intValuation_eq_one_iff.2 hp,
    one_pow, one_mul]
end GlobalTheory.HilbertThetaSeries.DenP
