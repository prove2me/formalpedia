-- Prove2me | solution 1 for GlobalTheory.AntiLAdic.isPlaceOver_moveVal_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:15.631231+00:00
-- url     : https://prove2.me/submissions/bc876548-0b5e-4e7e-9d5b-6895731ce3a3

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_71.hex_ff.Thm_GlobalTheory_AntiRamConj_moveVal_lt_one
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiLAdic
variable {E : Type} [Field E] [NumberField E]
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.AntiLAdic
namespace _root_.GlobalTheory.AntiLAdic
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra E Ω] {c : E ≃+* E} {cc : Ω ≃+* Ω}
    (hcc : ∀ x : E, cc (algebraMap E Ω x) = algebraMap E Ω (c x)) {v v' : HeightOneSpectrum (𝓞 E)}
    (h : _root_.GlobalTheory.Mem.Chr.ConjPl c v v') {B : ValuationSubring Ω} (hB : _root_.Formalism.ConjugateSelfDual.IsPlaceOver B v) : _root_.Formalism.ConjugateSelfDual.IsPlaceOver (_root_.GlobalTheory.AntiRamConj.moveVal cc B) v' := by
  intro x
  rw [_root_.GlobalTheory.AntiRamConj.moveVal_lt_one]
  have hx : cc.symm (algebraMap E Ω x) = algebraMap E Ω (c.symm x) := by
    rw [RingEquiv.symm_apply_eq, hcc, RingEquiv.apply_symm_apply]
  rw [hx]
  let y : 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv c.symm x
  have hy : (y : E) = c.symm x := rfl
  have key := (_root_.GlobalTheory.Mem.Chr.conjPl_iff_mem c v v').mp h y x
    (by rw [hy, RingEquiv.apply_symm_apply])
  rw [← key, ← hB y, hy]
end _root_.GlobalTheory.AntiLAdic
end GlobalTheory.AntiLAdic
