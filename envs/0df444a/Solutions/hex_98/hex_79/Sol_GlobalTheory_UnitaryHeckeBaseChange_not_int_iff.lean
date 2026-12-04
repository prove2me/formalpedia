-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.not_int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:01:11.336633+00:00
-- url     : https://prove2.me/submissions/e7823e90-459a-4426-9908-87b0769ad7e9

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_finPart_mem_intAE_iff
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_3e.hex_71.Thm_GlobalTheory_PlaceIdem_val_inv_le_one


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
theorem _root_.solution {e : AE F E} (he : e * e = e) {x : 𝓞 E} (hx : x ≠ 0) :
    finPart F E (e * incA F E ((x : E)⁻¹)) ∉ intAE F E ↔ ∃ Q, (toAdele F E e).2 Q ≠ 0 ∧ x ∈ Q.asIdeal := by
  rw [finPart_mem_intAE_iff, not_forall]
  refine exists_congr fun Q => ?_
  rw [RingHom.map_mul, ev_mul, toAdele_incA]
  by_cases h0 : (toAdele F E e).2 Q = 0
  · rw [h0, zero_mul]
    exact iff_of_false (fun h => h (zero_mem _)) (fun h => h.1 rfl)
  · have h1 : (toAdele F E e).2 Q = 1 :=
      mul_left_cancel₀ h0 (by rw [← ev_mul, ← RingHom.map_mul, he, mul_one])
    rw [h1, one_mul]
    exact ((GlobalTheory.PlaceIdem.val_inv_le_one Q hx).not.trans not_not).trans (and_iff_right one_ne_zero).symm
end GlobalTheory.UnitaryHeckeBaseChange
