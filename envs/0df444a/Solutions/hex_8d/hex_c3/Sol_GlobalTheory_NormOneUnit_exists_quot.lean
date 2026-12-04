-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:07.557675+00:00
-- url     : https://prove2.me/submissions/8b435576-8a02-473c-9bef-87036718c67f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.NormOneUnit
theorem _root_.solution {E : Type} [Field E] [CharZero E] [StarRing E] (hc : ∃ a : E, star a ≠ a) {z : E} (hz : z * star z = 1) :
    ∃ x : Eˣ, (x : E) = z * star (x : E) := by
  have key : ∀ a : E, z * star (a + z * star a) = a + z * star a := by
    intro a
    rw [star_add, star_mul, star_star]
    linear_combination a * hz
  by_cases h1 : (1 : E) + z * star 1 = 0
  · obtain ⟨a, ha⟩ := hc
    have hz1 : z = -1 := by
      rw [star_one, mul_one] at h1
      linear_combination h1
    have h0 : a + z * star a ≠ 0 := by
      rw [hz1]
      intro h0
      apply ha
      linear_combination -h0
    exact ⟨Units.mk0 _ h0, (key a).symm⟩
  · exact ⟨Units.mk0 _ h1, (key 1).symm⟩
end GlobalTheory.NormOneUnit
