-- Prove2me | solution 1 for UpperTheory.V.SmallClassNumbers.exists_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:03.355313+00:00
-- url     : https://prove2.me/submissions/f26a33ce-2b50-486e-9b86-61f9530f3089

import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Definitions.hex_5a.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_LenEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6c.hex_5d.Thm_GroundTheory_LocalField_isDiscreteValuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers
variable (Ω : Type) [Field Ω] [CharZero Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ)
namespace UpperTheory.V.SmallClassNumbers
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∃ c : Coef l, c.O = ⊥ := by
  let e := Algebra.botEquivOfInjective (R := ℤ_[l]) (A := PadicAlgCl l) (by
    rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] (PadicAlgCl l)]
    exact (algebraMap ℚ_[l] (PadicAlgCl l)).injective.comp (IsFractionRing.injective ℤ_[l] ℚ_[l]))
  exact ⟨⟨⊥, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm,
    Module.Finite.equiv e.symm.toLinearEquiv⟩, rfl⟩
end UpperTheory.V.SmallClassNumbers
