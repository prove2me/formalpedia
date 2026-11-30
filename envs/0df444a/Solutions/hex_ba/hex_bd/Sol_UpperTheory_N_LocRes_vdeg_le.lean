-- Prove2me | solution 1 for UpperTheory.N.LocRes.vdeg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:24:31.426432+00:00
-- url     : https://prove2.me/submissions/815fac50-9f76-4899-afa9-650d49a3e341

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_69.hex_cf.Thm_GlobalTheory_Cyc_finrank_Ks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.LocRes
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.LocRes
theorem _root_.solution (K : FinExt l) {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    padicValNat l (Module.finrank ℚ_[l] ↥(Ks K m)) - padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) ≤ m := by
  have hp : l.Prime := Fact.out
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have : FiniteDimensional ℚ_[l] ↥(K0 K) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
  have h0 : Module.finrank ℚ_[l] ↥(K0 K) ≠ 0 := Module.finrank_pos.ne'
  have h1 : l - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have key : ∀ j, 1 ≤ j → padicValNat l (Module.finrank ℚ_[l] ↥(Ks K j)) =
      padicValNat l (Module.finrank ℚ_[l] ↥(K0 K)) + (padicValNat l (l - 1) + (j - 1)) := by
    intro j hj
    rw [GlobalTheory.Cyc.finrank_Ks K j hj, padicValNat.mul h0 (mul_ne_zero h1 (pow_ne_zero _ hp.ne_zero)),
      padicValNat.mul h1 (pow_ne_zero _ hp.ne_zero), padicValNat.prime_pow]
  rw [key m hm, key s hs]
  omega
end UpperTheory.N.LocRes
