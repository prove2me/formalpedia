-- Prove2me | solution 1 for GlobalTheory.GLq.Label.label_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:10.316011+00:00
-- url     : https://prove2.me/submissions/0c9f487d-6c54-4761-bc3b-1cd99952afe7

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_2b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLnStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_b8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZeroStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackeyStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Theorems.hex_db.hex_3e.Thm_GlobalTheory_GLq_Label_ip_ne_zero_of_common
import Theorems.hex_74.hex_08.Thm_GlobalTheory_GLq_Label_map_fst_eq
import Theorems.hex_85.hex_cc.Thm_GlobalTheory_GLq_Label_cusp_snd
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_GLq_Label_char_snd
import Theorems.hex_ec.hex_bf.Thm_GlobalTheory_T_characterPairing_harishChandra_cuspidal_mackey
import Theorems.hex_63.hex_5d.Thm_GlobalTheory_T_harishChandraProductList_isCharacter_and_perm_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Label
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Label
theorem _root_.solution (L : LabelDatum g) (hg : 5 ≤ g) {n : ℕ} (χ : Gn g n → ℂ) (hχ : IsIrr χ)
    (f f' : (ZMod g)[X]) (h : HasLabel L χ f) (h' : HasLabel L χ f') : f = f' := by
  obtain ⟨Q, hQ, hdQ, rfl, hχQ⟩ := h
  obtain ⟨Q', hQ', hdQ', rfl, hχQ'⟩ := h'
  have hc := GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g (Q.map Prod.snd) (Q.map Prod.snd) n hdQ.symm (char_snd L Q hQ)
  have hc' := GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g (Q'.map Prod.snd) (Q'.map Prod.snd) n hdQ'.symm (char_snd L Q' hQ')
  have hne := ip_ne_zero_of_common χ _ _ hχ hc.1 hc'.1 hχQ hχQ'
  have hperm : (Q.map Prod.snd).Perm (Q'.map Prod.snd) := by
    by_contra hp
    exact hne ((GlobalTheory.T.characterPairing_harishChandra_cuspidal_mackey g _ _ n hdQ hdQ' (cusp_snd L Q hQ) (cusp_snd L Q' hQ')).1 hp)
  rw [map_fst_eq L hg Q hQ, map_fst_eq L hg Q' hQ']
  exact (hperm.map (lab L)).prod_eq
end GlobalTheory.GLq.Label
