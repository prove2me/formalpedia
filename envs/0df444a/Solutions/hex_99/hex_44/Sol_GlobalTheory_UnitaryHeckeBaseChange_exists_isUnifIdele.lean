-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.exists_isUnifIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:23:14.408159+00:00
-- url     : https://prove2.me/submissions/e6551915-a4e1-4bbd-82c9-8efc951dfd58

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_7d.hex_03.Thm_GlobalTheory_UnitaryHeckeBaseChange_ideleEquiv_apply
import Theorems.hex_00.hex_b2.Thm_GlobalTheory_UnitaryHeckeBaseChange_isUnifIdele_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : ∃ x, IsUnifIdele σ P x := by
  obtain ⟨r, hr⟩ := P.intValuation_exists_uniformizer
  have hv : Valued.v (algebraMap E (P.adicCompletion E) r) = WithZero.exp (-1 : ℤ) := by
    rw [Formalism.UG.P.levelaf_valued_algebraMap, ← hr]
    exact P.valuation_of_algebraMap r
  have h0 : algebraMap E (P.adicCompletion E) r ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  obtain ⟨x, hx⟩ := (ideleEquiv h).surjective (localIdele P (Units.mk0 _ h0))
  rw [ideleEquiv_apply] at hx
  exact ⟨x, (isUnifIdele_iff h P x).2 ⟨Units.mk0 _ h0, hv, ⟨r, rfl⟩, hx⟩⟩
end GlobalTheory.UnitaryHeckeBaseChange
