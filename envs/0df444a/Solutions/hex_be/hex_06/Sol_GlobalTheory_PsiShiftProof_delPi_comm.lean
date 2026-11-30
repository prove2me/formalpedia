-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.delPi_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:40.898279+00:00
-- url     : https://prove2.me/submissions/72afaf9c-0942-40aa-89fc-d5b26bff51cc

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_PsiShiftProof_hom_opp
import Theorems.hex_15.hex_72.Thm_GlobalTheory_PsiShiftProof_delPi_coe
import Theorems.hex_43.hex_13.Thm_GlobalTheory_PsiLemmaCompare_binom_const
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (t : ℤ_[l]ˣ) (m : ℕ) (h0 : PowerSeries.constantCoeff ((1 + PowerSeries.X : k⟦X⟧) ^ m - 1) = 0)
    (h1 : ((1 + PowerSeries.X : k⟦X⟧) ^ m - 1) ≠ 0) (x : k⸨X⸩) :
    delPi k t (substHom _ h0 h1 x) = substHom _ h0 h1 (delPi k t x) := by
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hb : PowerSeries.HasSubst (onePlusPow k l t - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (binom_const (k := k) (t : ℤ_[l]))
  have key : PowerSeries.subst (onePlusPow k l t - 1) ((1 + PowerSeries.X : k⟦X⟧) ^ m - 1) =
      PowerSeries.subst ((1 + PowerSeries.X : k⟦X⟧) ^ m - 1) (onePlusPow k l t - 1) := by
    have := hom_opp (PowerSeries.substAlgHom ha : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom m
      (by simp [PowerSeries.substAlgHom_X]) t
    rw [← PowerSeries.coe_substAlgHom ha, ← PowerSeries.coe_substAlgHom hb, map_sub, map_sub, map_pow, map_add,
      PowerSeries.substAlgHom_X, map_one, map_one]
    rw [show (PowerSeries.substAlgHom ha : k⟦X⟧ →ₐ[k] k⟦X⟧) (onePlusPow k l t) = _ from this]
    simp
  have : (delPi k t).comp (substHom _ h0 h1) = (substHom _ h0 h1).comp (delPi k t) := by
    refine hom_ext fun a => ?_
    simp only [RingHom.comp_apply, delPi_coe, substHom_coe]
    rw [PowerSeries.subst_comp_subst_apply ha hb, PowerSeries.subst_comp_subst_apply hb ha, key]
  exact RingHom.congr_fun this x
end GlobalTheory.PsiShiftProof
