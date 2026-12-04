-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.mix_eq_localIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:15.443149+00:00
-- url     : https://prove2.me/submissions/85b3fd4f-99c2-407e-ac59-4953e61d0c37

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_34.hex_9d.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_mul
import Theorems.hex_d1.hex_55.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_add
import Theorems.hex_1d.hex_e4.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_one_sub
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
import Theorems.hex_ef.hex_b7.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_add
import Theorems.hex_2e.hex_6f.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_one_sub
import Theorems.hex_37.hex_66.Thm_GlobalTheory_UnitaryHeckeBaseChange_localIdele_same
import Theorems.hex_de.hex_81.Thm_GlobalTheory_UnitaryHeckeBaseChange_localIdele_ne
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_IdemSupport_ev_add
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul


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
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : AdeleRing (𝓞 E) E} (ha : IsIndicator {P} a)
    (y : AdeleRing (𝓞 E) E) (u : (P.adicCompletion E)ˣ) (hu : y.2 P = u) :
    a * y + (1 - a) = (localIdele P u).val := by
  refine Prod.ext ?_ (FiniteAdeleRing.ext _ fun Q => ?_)
  · rw [fst_add, fst_mul, fst_one_sub, ha.1, zero_mul, zero_add, sub_zero]
    rfl
  · rw [ev_add, ev_mul, ev_one_sub]
    by_cases hQ : Q = P
    · subst hQ
      rw [ha.2.1 Q rfl, localIdele_same, hu, one_mul, sub_self, add_zero]
    · rw [ha.2.2 Q hQ, localIdele_ne hQ, zero_mul, zero_add, sub_zero]
end GlobalTheory.UnitaryHeckeBaseChange
