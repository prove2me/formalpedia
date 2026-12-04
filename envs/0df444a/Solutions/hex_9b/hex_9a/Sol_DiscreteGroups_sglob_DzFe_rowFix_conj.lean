-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.rowFix_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:58.566214+00:00
-- url     : https://prove2.me/submissions/5c7557ee-221c-40f5-9259-3f2dd009c1ff

import Mathlib
import Definitions.hex_89.hex_17.Def_Development_DiscreteGroups_GlobalIrreducibility_LongEltCornerEqCyc
import Definitions.hex_d4.hex_fc.Def_Development_DiscreteGroups_GlobalIrreducibility_RowFixConj
import Theorems.hex_fd.hex_4c.Thm_DiscreteGroups_sglob_DzFe_conj_apply
import Theorems.hex_78.hex_d7.Thm_DiscreteGroups_sglob_DzFe_exists_corner
import Theorems.hex_a0.hex_cb.Thm_DiscreteGroups_sglob_DzFe_rot_inv_val
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution [Fact g.Prime] {m k : ℕ} (hk : k < m) (h : GL (Fin (m + 1)) (ZMod g))
    (hh : IsRowFix (m - 1 - k) h) :
    ∃ b : GL (Fin m) (ZMod g), (∀ i l : Fin m, i < l → (b : Matrix (Fin m) (Fin m) (ZMod g)) i l = 0) ∧
      corner b = cyc g (m + 1) ^ k * h * (cyc g (m + 1) ^ k)⁻¹ := by
  apply exists_corner
  · intro l
    rw [conj_apply]
    have ha := rot_inv_val hk.le (Fin.last m)
    have hal := ((finRotate (m + 1) ^ k)⁻¹ (Fin.last m)).isLt
    rw [Fin.val_last] at ha
    rw [hh.1 ((finRotate (m + 1) ^ k)⁻¹ (Fin.last m)) ((finRotate (m + 1) ^ k)⁻¹ l) (by omega)]
    by_cases e : l = Fin.last m
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg e, if_neg]
      intro e2; exact e (Equiv.injective _ e2).symm
  · intro i
    rw [conj_apply]
    have ha := rot_inv_val hk.le i
    have hb := rot_inv_val hk.le (Fin.last m)
    have hbl := ((finRotate (m + 1) ^ k)⁻¹ (Fin.last m)).isLt
    have hil := i.isLt
    rw [Fin.val_last] at hb
    by_cases ha0 : (((finRotate (m + 1) ^ k)⁻¹ i : Fin (m + 1)) : ℕ) = 0
    · rw [hh.2 ((finRotate (m + 1) ^ k)⁻¹ i) ((finRotate (m + 1) ^ k)⁻¹ (Fin.last m)) ha0 (by omega)
        (by omega), if_neg]
      intro e
      have := congrArg Fin.val e
      rw [Fin.val_last] at this
      omega
    · rw [hh.1 _ _ ha0]
      by_cases e : i = Fin.last m
      · subst e; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg e, if_neg]
        intro e2; exact e (Equiv.injective _ e2)
  · intro i l hil
    rw [conj_apply]
    have ha := rot_inv_val hk.le i.castSucc
    have hb := rot_inv_val hk.le l.castSucc
    have hbl := ((finRotate (m + 1) ^ k)⁻¹ l.castSucc).isLt
    have hil' : (i : ℕ) < l := hil
    have hll := l.isLt
    rw [Fin.coe_castSucc] at ha hb
    by_cases ha0 : (((finRotate (m + 1) ^ k)⁻¹ i.castSucc : Fin (m + 1)) : ℕ) = 0
    · exact hh.2 ((finRotate (m + 1) ^ k)⁻¹ i.castSucc) ((finRotate (m + 1) ^ k)⁻¹ l.castSucc) ha0
        (by omega) (by omega)
    · rw [hh.1 _ _ ha0, if_neg]
      intro e2
      have := congrArg Fin.val (Equiv.injective _ e2)
      rw [Fin.coe_castSucc, Fin.coe_castSucc] at this
      omega
end DiscreteGroups.sglob.DzFe
