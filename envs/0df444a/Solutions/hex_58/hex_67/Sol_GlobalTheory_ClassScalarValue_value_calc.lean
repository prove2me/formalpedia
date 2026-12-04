-- Prove2me | solution 1 for GlobalTheory.ClassScalarValue.value_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:19:35.809476+00:00
-- url     : https://prove2.me/submissions/3ebadc86-87b4-401f-abbd-b29413830c40

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuationStatement
import Definitions.hex_d9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisorStatement
import Definitions.hex_7b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicCharacterEqProdUnramifiedValueZpowStatement
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClassScalarValue
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.Pj GlobalTheory.IdemSupport
open scoped TensorProduct Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ClassScalarValue
theorem _root_.solution {x : ℂ} {q : ℚ} {a N m : ℕ} (hq : 0 < q) (ha : a ≠ 0) (hm : m ≠ 0) (h : q ^ 2 * (N : ℚ) = a) :
    (x * (Real.sqrt a : ℝ))⁻¹ * (q : ℂ) * (m : ℂ)⁻¹ * ((m * N : ℕ) : ℂ) = x⁻¹ * (Real.sqrt N : ℝ) := by
  have h1 : Real.sqrt a = q * Real.sqrt N := by
    have : (a : ℝ) = (q : ℝ) ^ 2 * N := by exact_mod_cast h.symm
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by exact_mod_cast hq.le)]
  have hN : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at h
    exact ha (by exact_mod_cast h.symm)
  have h2 : (N : ℂ) = (Real.sqrt N : ℝ) * (Real.sqrt N : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have h3 : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := fun h0 => hN (by rw [h0, mul_zero] at h2; exact_mod_cast h2)
  have h4 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h5 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [h1, Nat.cast_mul, h2, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_inv]
  generalize ((Real.sqrt N : ℝ) : ℂ) = s at *
  field_simp
end GlobalTheory.ClassScalarValue
