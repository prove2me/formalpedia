-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.chiAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:08.801089+00:00
-- url     : https://prove2.me/submissions/08b04867-4231-409c-b60b-ca82f97e922c

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_00.hex_b2.Thm_GlobalTheory_UnitaryHeckeBaseChange_isUnifIdele_iff
import Theorems.hex_99.hex_44.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_isUnifIdele
import Theorems.hex_e4.hex_15.Thm_GlobalTheory_UnitaryHeckeBaseChange_isUnramAt_iff
import Theorems.hex_37.hex_55.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_UnitaryHeckeChar_valueAt_eq
import Theorems.hex_5f.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_UnitaryHeckeChar_valueAt_of_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (h : IsCMExt F E σ)
include h
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (χ : UnitaryHeckeChar E) (P : HeightOneSpectrum (𝓞 E)) :
    chiAt σ (pull F χ) P = χ.valueAt P := by
  by_cases hχ : χ.IsUnramifiedAt P
  · have hc : IsUnramAt σ (pull F χ) P ∧ ∃ x, IsUnifIdele σ P x :=
      ⟨(isUnramAt_iff h χ P).2 hχ, exists_isUnifIdele h P⟩
    obtain ⟨ϖ, hϖ, -, e⟩ := (isUnifIdele_iff h P _).1 hc.2.choose_spec
    rw [chiAt, dif_pos hc, χ.valueAt_eq hχ hϖ]
    exact congrArg (fun y => ((χ.toHom y : Circle) : ℂ)) e
  · rw [chiAt, dif_neg fun hc => hχ ((isUnramAt_iff h χ P).1 hc.1), χ.valueAt_of_ramified hχ]
end GlobalTheory.UnitaryHeckeBaseChange
