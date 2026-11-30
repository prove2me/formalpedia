-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.lenN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:05:37.576369+00:00
-- url     : https://prove2.me/submissions/7d335571-fd93-4541-91bd-5ff5b4260f8b

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_da.hex_6e.Thm_GlobalTheory_SelmerLevel_Comp_length_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_91.Thm_GlobalTheory_addVal_algebraMap
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_length_baseChange_dvr
import Theorems.hex_e5.hex_30.Thm_GlobalTheory_ramificationIdx_maximalIdeal_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [Module.Finite O O']
  {ι : Type} [Fintype ι] {b : Module.Basis ι O O'}
namespace GlobalTheory.SelmerLevel
theorem _root_.solution {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
    (S : Comp b A A') (l : ℕ) : Formalism.MainNotions.BlochKatoReduction.Gen.lenN O' l A' = Formalism.MainNotions.BlochKatoReduction.Gen.lenN O l A := by
  have he := GlobalTheory.ramificationIdx_maximalIdeal_pos O O'
  unfold Formalism.MainNotions.BlochKatoReduction.Gen.lenN
  rw [S.length_eq, GlobalTheory.length_baseChange_dvr, ← map_natCast (algebraMap O O'), GlobalTheory.addVal_algebraMap,
    ENat.toNat_mul, ENat.toNat_coe, ENat.toENNReal_mul, Nat.cast_mul, ENat.toENNReal_coe]
  exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast he.ne') (ENNReal.natCast_ne_top _)
end GlobalTheory.SelmerLevel
