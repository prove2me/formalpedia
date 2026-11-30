-- Prove2me | solution 1 for PI.InSClassConstW.inSF_iff_of_dcrel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:14.523435+00:00
-- url     : https://prove2.me/submissions/cbee68cf-0d4c-40b0-9374-49907a7f9850

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Theorems.hex_75.hex_b0.Thm_PI_InSClassConstW_Xflag_eq_of_inSF
import Theorems.hex_36.hex_f6.Thm_PI_InSClassConstW_diff_of_flag
import Theorems.hex_0b.hex_4f.Thm_PI_InSClassConstW_flag_of_inSF_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.InSClassConstW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {x y : LFlag S r T'}
    (h : DCRel Λ F x y) : InSF F x ↔ InSF F y := by
  obtain ⟨n, hn, m, hm, hfr, -⟩ := h
  constructor
  · intro hx
    have hfl : ∀ j, Xflag x j = Xflag F j := Xflag_eq_of_inSF hx
    obtain ⟨hd1, hd2⟩ := diff_of_flag hn hm hfr hfl
    obtain ⟨hx1, hx2⟩ := hx
    unfold InSF
    refine ⟨fun a => ?_, ?_⟩
    · have h3 := add_mem (hd1 a) (hx1 a)
      rw [sub_add_sub_cancel] at h3
      exact h3
    · have h3 := add_mem hd2 hx2
      rw [sub_add_sub_cancel] at h3
      exact h3
  · intro hy
    have hfl := flag_of_inSF_right hn hm hfr hy
    obtain ⟨hd1, hd2⟩ := diff_of_flag hn hm hfr hfl
    obtain ⟨hy1, hy2⟩ := hy
    unfold InSF
    refine ⟨fun a => ?_, ?_⟩
    · have h3 := sub_mem (hy1 a) (hd1 a)
      rw [sub_sub_sub_cancel_left] at h3
      exact h3
    · have h3 := sub_mem hy2 hd2
      rw [sub_sub_sub_cancel_left] at h3
      exact h3
end PI.InSClassConstW
