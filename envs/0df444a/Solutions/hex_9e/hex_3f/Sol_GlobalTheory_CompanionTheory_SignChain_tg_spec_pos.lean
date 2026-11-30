-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.tg_spec_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:34.257754+00:00
-- url     : https://prove2.me/submissions/f52605eb-5a77-4f2e-8fcd-e4d1db136e83

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_6e.hex_7b.Thm_GlobalTheory_CompanionTheory_SignChain_sle_trans
import Theorems.hex_9d.hex_e5.Thm_GlobalTheory_CompanionTheory_SignChain_zero_sle
import Theorems.hex_10.hex_e0.Thm_GlobalTheory_CompanionTheory_SignChain_hi_mem
import Theorems.hex_90.hex_9d.Thm_GlobalTheory_CompanionTheory_SignChain_sle_hi
import Theorems.hex_5d.hex_cb.Thm_GlobalTheory_CompanionTheory_SignChain_eq_of_ne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution {ε : SignType} (hε : ε ≠ 0) {i : Fin m} {c : Finset (Fin m → SignType)}
    (hc : IsChain SLe (↑c : Set (Fin m → SignType))) (hN : ¬ (c.filter fun e => e i = -ε).Nonempty) :
    ∃ e, (e = 0 ∨ e ∈ c) ∧ e i = 0 ∧ tg ε i c = Function.update e i ε ∧
      ∀ x ∈ c, SLe (tg ε i c) x ∨ SLe x (tg ε i c) := by
  have hZ : (insert 0 (c.filter fun e => e i = 0)).Nonempty := Finset.insert_nonempty _ _
  have hcZ : IsChain SLe (↑(insert 0 (c.filter fun e => e i = 0)) : Set (Fin m → SignType)) := by
    rw [Finset.coe_insert]
    refine IsChain.insert (hc.mono (by
      intro x hx; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)) fun b _ _ => Or.inl (zero_sle b)
  have hmem := hi_mem hZ
  have hmax := fun x (hx : x ∈ insert 0 (c.filter fun e => e i = 0)) => sle_hi hZ hcZ hx
  set e := hi (insert 0 (c.filter fun e => e i = 0)) with he
  have ht : tg ε i c = Function.update e i ε := by rw [tg, if_neg hN]
  have hor : e = 0 ∨ (e ∈ c ∧ e i = 0) := by
    rcases Finset.mem_insert.mp hmem with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mp h)
  have hei : e i = 0 := by
    rcases hor with h | h
    · rw [h]; rfl
    · exact h.2
  refine ⟨e, hor.imp id And.left, hei, ht, fun x hx => ?_⟩
  rw [ht]
  have het : SLe e (Function.update e i ε) := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hj hei
    rw [Function.update_of_ne hji]
  by_cases hx0 : x i = 0
  · exact Or.inr (sle_trans (hmax x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hx0⟩))) het)
  · have hxn : x i ≠ -ε := fun h =>
      hN ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    have hxε : x i = ε := eq_of_ne hε hx0 hxn
    have hex : SLe e x := by
      rcases hor with h | h
      · rw [h]; exact zero_sle x
      · have hne : e ≠ x := by
          intro h'; rw [h'] at hei; exact hx0 hei
        rcases hc (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hx) hne with h' | h'
        · exact h'
        · exact absurd ((h' i hx0).symm.trans hei) hx0
    refine Or.inl fun j hj => ?_
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact hxε
    · rw [Function.update_of_ne hji] at hj ⊢; exact hex j hj
end GlobalTheory.CompanionTheory.SignChain
